"""Small exact tests of the GCI, CI and upper-set constructions in ATG-referee section A.8.

Only Python standard library. Tests never infer universal claims from bounded searches.
"""
from __future__ import annotations
import json
from pathlib import Path
from itertools import product
from math import gcd
import sys

def mm(A,B,m):
    cols=list(zip(*B))
    return [[sum(x*y for x,y in zip(a,b))%m for b in cols] for a in A]

def sub(A,B,m):
    return [[(x-y)%m for x,y in zip(a,b)] for a,b in zip(A,B)]

def neg(A,m):
    return [[(-x)%m for x in a] for a in A]

def eye(d):
    return [[int(i==j) for i in range(d)] for j in range(d)]

def diag(d):
    return [[v*int(i==j) for i,v in enumerate(d)] for j in range(len(d))]

def block(A,B,C,D):
    return [a+b for a,b in zip(A,B)]+[c+d for c,d in zip(C,D)]

def dot(a,b,m):
    return sum(x*y for x,y in zip(a,b))%m

def labels(x,h,z):
    # Scheme data x*x=h and either h+x=z or h=z, with z=0.
    points={'O':(1,1,1),'I':(1,1,0),'P0':(0,0,1),
            'P1':(1,0,1),'Px':(x,0,1),'Ph':(h,0,1),'Pz':(z,0,1),
            'D1':(1,1,1),'Dx':(x,x,1),'Dh':(h,h,1),'Dz':(z,z,1),
            'one_x':(1,x,1),'x_h':(x,h,1),'z_x':(z,x,1)}
    lines={'ax':(-1,0,1),'ay':(0,-1,1),'diag':(1,-1,0),
           'L1':(1,0,-1),'Lx':(1,0,-x),'Lh':(1,0,-h),'Lz':(1,0,-z),
           'H1':(0,1,-1),'Hx':(0,1,-x),'Hh':(0,1,-h),'Hz':(0,1,-z),
           'mul':(-x,1,0),'add':(1,-1,-h)}
    F=[('O','ax'),('O','ay'),('O','diag'),('I','diag'),('O','L1'),
       ('one_x','L1'),('one_x','Hx'),('x_h','Lx'),('x_h','Hh'),
       ('z_x','Lz'),('z_x','Hx'),('one_x','mul'),('x_h','mul'),
       ('I','add'),('Ph','add'),('Pz','Lz'),('P0','Lz')]
    for tag in ('1','x','h','z'):
        F.extend([('P'+tag,'L'+tag),('D'+tag,'L'+tag),
                  ('D'+tag,'diag'),('D'+tag,'H'+tag)])
    return points,lines,F

def gauge_test(x,h,z,m,plus,t):
    points,lines,F=labels(x,h,z)
    F.append(('z_x','add') if plus else ('Pz','Lh'))
    units=[i for i in range(m) if gcd(i,m)==1]
    def unit(i):
        return units[(t+3*i+1)%len(units)]
    rows=[]
    cols=[]
    label={}
    scales=(unit(0),unit(1),1)
    for tag,row in points.items():
        idx=len(rows)
        label[tag]=idx
        pivot=0 if tag=='I' else 2
        v=[a*y%m for a,y in zip(row,scales)]
        c=unit(idx+2)*pow(v[pivot],-1,m)%m
        rows.append([a*c%m for a in v])
        cols.append([int(i==pivot)*pow(unit(idx+2),-1,m) for i in range(3)])
    for tag,col in lines.items():
        idx=len(rows)
        label[tag]=idx
        pivot=(2 if tag in ('ax','ay') else 1 if tag.startswith('H') or tag=='mul' else 0)
        v=[a*pow(y,-1,m)%m for a,y in zip(col,scales)]
        c=unit(idx+2)*pow(v[pivot],-1,m)%m
        rows.append([int(i==pivot)*pow(unit(idx+2),-1,m) for i in range(3)])
        cols.append([a*c%m for a in v])
    for j in range(3):
        for _ in range(2):
            u=unit(len(rows)+2)
            rows.append([u*int(i==j) for i in range(3)])
            cols.append([pow(u,-1,m)*int(i==j) for i in range(3)])
    n=len(rows)
    assert all(dot(a,b,m)==1 for a,b in zip(rows,cols))
    idx={(label[p],label[l]) for p,l in F}|{(i,i) for i in range(n)}
    assert all(dot(rows[i],cols[j],m)==int(i==j) for i,j in idx)
    for i in range(n):
        for z0 in range(3):
            assert any(j!=i and gcd(cols[j][z0],m)==1
                       and all(not a for l,a in enumerate(cols[j]) if l!=z0)
                       for j in range(n))
    A=rows
    B=[list(z) for z in zip(*cols)]
    D=diag([unit(i+10) for i in range(n)])
    Di=diag([pow(unit(i+10),-1,m) for i in range(n)])
    E=sub(eye(3),mm(B,A,m),m)
    H=mm(Di,sub(eye(n),mm(A,B,m),m),m)
    J=[[1,t,0],[0,1,1],[0,0,1]]
    Ji=[[1,-t,t],[0,1,-1],[0,0,1]]
    G=block(A,D,mm(J,E,m),neg(mm(J,mm(B,D,m),m),m))
    Gi=block(B,Ji,H,neg(mm(Di,mm(A,Ji,m),m),m))
    assert mm(G,Gi,m)==eye(n+3)==mm(Gi,G,m)
    assert all(Gi[3+i][j]==0 for i,j in idx)
    assert all(G[i][3+j]==0 for i in range(n) for j in range(n) if i!=j)
    return n

def run():
    rows={}
    tested=0
    matrices=0
    for m in range(2,13):
        r=[0,0]
        for x,h,z in product(range(m),repeat=3):
            pts,L,F=labels(x,h,z)
            for plus in (0,1):
                ok=all(dot(pts[p],L[l],m)==0 for p,l in F)
                ok=ok and (dot(pts['z_x'],L['add'],m)==0 if plus else dot(pts['Pz'],L['Lh'],m)==0)
                assert ok==((x*x-h)%m==0 and (h+plus*x-z)%m==0 and z==0)
                tested+=1
                if ok:
                    r[plus]+=1
                    for t in range(3):
                        n=gauge_test(x,h,z,m,plus,t)
                        matrices+=1
        rows[str(m)]=r
    assert rows['4'][0]==2 and rows['12'][1]==4
    # Independent check of the 3x3 inverse formula over rings with zero divisors.
    gates=0
    for m in range(2,10):
        for s in range(1,m):
            if gcd(s,m)!=1:continue
            t=pow(s,-1,m)
            for x,y,z in product(range(m),repeat=3):
                A=[[s,x,z],[0,s,y],[0,0,s]]
                B=[[t,(-x*t*t)%m,((x*y-s*z)*t*t*t)%m],
                   [0,t,(-y*t*t)%m],[0,0,t]]
                assert mm(A,B,m)==eye(3)==mm(B,A,m)
                assert (B[0][2]==0)==((x*y-s*z)%m==0)
                gates+=1
    return {'modulus_to_roots_of_x2_and_x2_plus_x':rows,'affine_assignments':tested,
            'inverse_matrix_pairs':matrices,'n':n,'matrix_order':n+3,'ring_gate_assignments':gates}

if __name__=='__main__':
    raw=json.dumps(run(),sort_keys=True,indent=2)+'\n'
    path=Path(__file__).with_suffix('.json')
    if '--verify' in sys.argv:
        assert path.read_text(encoding='utf-8')==raw
        print('Verified',path.name)
    else:
        path.write_text(raw,encoding='utf-8')
    print(raw)
