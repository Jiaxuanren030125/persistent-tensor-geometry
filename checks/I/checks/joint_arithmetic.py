"""Finite independent consistency checks for review/ATG-referee.md.

The polynomial X^2-n is a small *decidable* test. This program does not
verify the MRDP theorem or prove any infinite assertion by finite sampling.
Python 3.10+, standard library. Run with --verify to check the JSON file.
"""
from __future__ import annotations
from fractions import Fraction as Q
from itertools import combinations, product, permutations
from pathlib import Path
from math import gcd, prod
import json
import sys

def det(a):
    n = len(a)
    return sum((-1)**sum(p[i] > p[j] for i in range(n) for j in range(i+1, n))
               * prod(a[i][p[i]] for i in range(n)) for p in permutations(range(n)))

def subrows(a, indices):
    return [a[i] for i in indices]

def wedge(a):
    return [det(subrows(a, z)) for z in combinations(range(len(a)),len(a[0]))]

def hermite_check():
    checked=0
    by_size={}
    for d in [(2,), (3,), (5,), (9,), (2,4), (3,6), (4,12), (5,10),
              (3,3,6), (5,10,20), (7,14,42)]:
        r=len(d)
        for t in range(115):
            a=[[((t+2)*(i+1)+(i+1)**2*(j+3)+t*t*(j+1)+(i==j)*(2*t+3))%17-8
                for j in range(r)] for i in range(r)]
            f=a+[[d[i]*(i==j) for j in range(r)] for i in range(r)]
            v=wedge(f)
            if gcd(*v)!=1:
                continue
            tail=gcd(*v[1:])
            assert tail==d[0] and gcd(v[0],tail)==1
            assert v[0]==det(a)
            by_size[r]=by_size.get(r,0)+1
            checked+=1
    assert set(by_size)=={1,2,3}
    return {'cases':checked,'by_size':{str(k):v for k,v in by_size.items()}}

def joint_frame():
    # Check the exact cardinality of unordered local and global residue classes.
    count=0
    for d in range(3,50):
        units=[z for z in range(d) if gcd(z,d)==1]
        labels={min(r,d-r) for r in units}
        assert len(labels)*2==len(units)
        for r,s in product(units,repeat=2):
            # Source vector f=(r,d). G in GL_2 preserves e1 up to sign.
            signs=[(a,b) for a,b in product((1,-1),repeat=2)
                   if (b*s-a*r)%d==0]
            if signs:
                a,b=signs[0]
                g=[[a,(b*s-a*r)//d],[0,b]]
                assert abs(det(g))==1
                assert [g[0][0]*r+g[0][1]*d,g[1][1]*d]==[b*s,b*d]
            assert bool(signs)==(min(r,d-r)==min(s,d-s))
            count+=1
    return count

gates=("x","t","n","square","alpha","beta","gamma","delta","result")
products=(("x","x","square"),("beta","gamma","delta"),("alpha","delta","result"))
def witness(n,x,t,s):
    vals=dict(x=x*s,t=t*s,n=n*s,square=x*x*s,alpha=(x*x-n)*s,
              beta=(2*t-1)*s,gamma=(3*t-1)*s,delta=(2*t-1)*(3*t-1)*s)
    vals["result"]=(x*x-n)*(2*t-1)*(3*t-1)*s
    out={'scalar':[[s]]}
    for key in gates:
        out[key]=[[s,vals[key]],[0,s]]
    for a,b,c in products:
        for sign in (1,-1):
            out[(c,sign)]=[[vals[a],vals[c]+sign*s],[s,vals[b]]]
    return out

def masks(n):
    # Entries are (coefficient, block, row, column).
    def scalar(a): return (a,"scalar",0,0)
    def var(a,x): return (a,x,0,1)
    def term(a,x,i,j): return (a,x,i,j)
    eq=[]
    for k in gates:
        eq.extend([[(1,k,0,0),scalar(-1)],[(1,k,1,1),scalar(-1)],[(1,k,1,0)]])
    for x,y,z in products:
        for sign in (1,-1):
            k=(z,sign)
            eq.extend([[term(1,k,0,0),var(-1,x)],
                       [term(1,k,0,1),var(-1,z),scalar(-sign)],
                       [term(1,k,1,0),scalar(-1)],
                       [term(1,k,1,1),var(-1,y)]])
    eq.extend([[var(1,"n"),scalar(-n)],
               [var(1,"alpha"),var(-1,"square"),var(1,"n")],
               [var(1,"beta"),var(-2,"t"),scalar(1)],
               [var(1,"gamma"),var(-3,"t"),scalar(1)],
               [var(1,"result")]])
    offsets={}
    rank=0
    blocks=witness(n,0,0,1)
    for k in blocks:
        offsets[k]=rank
        rank+=len(blocks[k])
    triples=[]
    for row in eq:
        assert len(row)==len({k for a,k,i,j in row}) and gcd(*(a for a,*_ in row))==1
        lamb={offsets[k]+i:a for a,k,i,j in row}
        u={offsets[k]+j:1 for a,k,i,j in row}
        triples.append((row,lamb,u))
    return offsets,rank,triples

def evaluate(n,w,mod=0):
    offsets,r,checks=masks(n)
    sparse={(offsets[k]+i,offsets[k]+j):z for k,v in w.items()
            for i,row in enumerate(v) for j,z in enumerate(row)}
    results=[]
    for row,lamb,u in checks:
        a=sum(k*sparse.get((i,j),0) for i,k in lamb.items() for j in u)
        assert a==sum(c*w[k][i][j] for c,k,i,j in row)
        results.append(a%mod if mod else a)
    return r, len(checks), results

def circuit_check():
    total=sols=local=0
    for n,x,t,s in product(range(8),range(-3,4),range(-3,4),(-1,1)):
        w=witness(n,x,t,s)
        r,l,eq=evaluate(n,w)
        assert not any(eq[:-1])
        assert all(abs(det(a))==1 for a in w.values())
        assert (eq[-1]==0)==(n==x*x)
        if eq[-1]==0: sols+=1
        total+=1
    for n,mod in product(range(8),range(2,48)):
        t=next(y for y in range(mod) if ((2*y-1)*(3*y-1))%mod==0)
        w=witness(n,0,t,1)
        assert all(gcd(det(a),mod)==1 for a in w.values())
        assert not any(evaluate(n,w,mod)[2])
        local+=1
    for x,y,z,s in product(range(-3,4),range(-3,4),range(-7,8),(-1,1)):
        assert all(abs(det([[x,z+t*s],[s,y]]))==1 for t in (1,-1))==(x*y==s*z)
    return {'test_polynomial':'(x*x-n)*(2*t-1)*(3*t-1)',
            'rank':r,'linear_masks':l,'block_inclusions':len(w),
            'integer_samples':total,'integer_satisfactions':sols,'local_samples':local}

def interleavings():
    # Coordinates in units of 1/2; 0=zero, -1=terminal, other integers=arm label.
    tests=0
    for k in (2,3,5,7):
        corners=[(8*i,8*(k-1-i)) for i in range(k)]
        def grade(x,y,which):
            a=[(i+1,min(x-i0,y-j0)) for i,(i0,j0) in enumerate(corners) if i0<=x and j0<=y]
            if not a:return 0
            if len(a)>=2:return -1
            i,t=a[0]
            return 0 if t<2*which else i if t<4+2*which else -1
        for x,y in product(range(-2,8*k+4),repeat=2):
            m,n=grade(x,y,0),grade(x,y,1)
            for d in (2,3,4,5,6):
                a,b=grade(x+d,y+d,0),grade(x+d,y+d,1)
                if n: assert a==-1
                if m==-1: assert b==-1
                if m>0: assert b==-1 or b==m
                if d==6 and m: assert b==-1
                tests+=1
        for i,(x,y) in enumerate(corners,1):
            assert all(grade(x+d,y+d,1)==0 for d in (0,1))
            assert all(grade(x+d,y+d,1)==i for d in (2,3,4,5))
    return tests
def cloud():
    # A triangle boundary and a filled triangle; different grades for their faces.
    H=20
    labels=[('o',),('w',)]
    f={}
    heights=[(0,0),(H,H)]
    for side in (0,1):
        for j in range(1,3+side):
            for sig in combinations(range(3),j):
                if sig==(0,):continue
                S=frozenset(sig)
                a,b=(j,j) if 1 in sig and 2 in sig else (int(1 in sig),int(2 in sig))
                f[side,S]=(a,b)
                for bit in (0,1):
                    labels.append(('face',side,S,bit))
                    heights.append((a,H) if bit==side else (H,a))
    n=len(labels)
    assert sorted(x for x,_ in heights)==sorted(y for _,y in heights)
    R=8*n*H
    def distance(i,j):
        i,j=sorted((i,j))
        if i==j:return 0
        if i==1 or j==1:return R
        _,s,t,b=labels[j]
        a2,b2=f[s,t]
        if i==0:
            return R+b2 if b or 0 in t else R+H
        _,v,u,d=labels[i]
        if s==v and b==d==0 and (u<=t or t<=u):
            return R+max(b2,f[s,u][1])
        return R+H
    def residue(i,j):
        return distance(i,j)**2-sum((heights[i][q]-heights[j][q])**2 for q in (0,1))
    gram=[[Q(residue(i,0)+residue(j,0)-residue(i,j),2) for j in range(1,n)] for i in range(1,n)]
    pivots=[]
    for i in range(n-1):
        v=gram[i][i]
        assert v>0
        pivots.append(v)
        for j in range(i+1,n-1):
            for k in range(i+1,n-1):
                gram[j][k]-=gram[j][i]*gram[i][k]/v
    states=0
    for s,r in product(sorted({0,H}|{x for t in heights for x in t}),
                       sorted({0,R-1,R,R+H}|{distance(i,j) for i in range(n) for j in range(n)})):
        isolation=[]
        for side in (0,1):
            vertices=[i for i in range(n) if heights[i][side]<=s]
            edges={(i,j) for i,j in combinations(vertices,2) if distance(i,j)<=r}
            if r>=R+H:
                assert len(edges)==len(vertices)*(len(vertices)-1)//2
            elif s>=H and r>=R:
                assert all(tuple(sorted((1,i))) in edges for i in vertices if i!=1)
            elif r<R:
                assert not edges
            else:
                for i in vertices:
                    if not i:continue
                    _,model,sig,bit=labels[i]
                    deg=sum(i in edge for edge in edges)
                    assert (bit==0)==(model==side)
                    if f[model,sig][1]>r-R:
                        assert deg==0
                    elif bit:
                        assert deg==1 and (0,i) in edges
                    else:
                        # This example has a connected active complex whenever nonempty.
                        assert deg>0 and ((0 in sig and (0,i) in edges) or 0 not in sig)
                for i,j in combinations([z for z in vertices if z>1 and labels[z][-1]==0],2):
                    u,v=labels[i][2],labels[j][2]
                    expected=(u<=v or v<=u) and max(f[side,u][1],f[side,v][1])<=r-R
                    assert ((i,j) in edges)==expected
            # Check the exact matching of pre-activation labels.

            isolation.append(sum(
                1 for i in vertices if i>1 and (
                 (r<R) or (s<H and r<R+H and f[labels[i][1],labels[i][2]][1]>r-R))))
            states+=1
        assert isolation[0]==isolation[1]
    return {'N':n,'checked_states':states,'strictly_positive_anchored_gram_pivots':len(pivots)}

def main():
    data={'rank_frame_checks':joint_frame(),'wedge_models':hermite_check(),
          'circuit':circuit_check(),'half_step_checks':interleavings(),'cloud':cloud()}
    raw=json.dumps(data,indent=2,sort_keys=True)+'\n'
    path=Path(__file__).with_suffix('.json')
    if '--verify' in sys.argv:
        assert path.read_text(encoding='utf-8')==raw
        print('Verified',path.name)
    else:
        path.write_text(raw,encoding='utf-8')
    print(raw)

if __name__=='__main__':
    main()
