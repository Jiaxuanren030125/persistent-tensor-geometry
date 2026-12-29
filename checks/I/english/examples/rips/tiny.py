"""Construct exact rational clouds for the worked example in RipsSpectrum.tex."""
from itertools import product,combinations
from pathlib import Path
import json,csv,sys
def pair(i,j):return (i,j) if i<j else (j,i)
V=list(product(range(4),range(6)))
# Numeric representation r0,r1,r2,s0,s1,s2, and vertex o numbered 24.
def v(i,a):return 6*(i%4)+a
edges=set()
for i,a in V:edges.add(pair(v(i,a),v(i+1,a)))
for i,a,b in product(range(4),range(3),range(3,6)):
    edges.add(pair(v(i,a),v(i,b)))
    edges.add(pair(v(i,a),v(i+1,b)))
assert len(edges)==96
marks=[[pair(v(0,i),v(1,j)) for j in (4,5)] for i in (1,2)]
base={e:i+1 for i,e in enumerate(sorted(edges-set(sum(marks,[]))))}
assert len(base)==92
order=[v(i,0) for i in range(4)]+[v(0,j) for j in (3,5,1,2,4)]
order += [v(i,j) for j in (3,4,5,1,2) for i in (1,2,3)]
assert len(set(order))==len(order)==24
for u,a in zip(order,list(range(110,118))+list(range(121,137)),strict=True):base[u,24]=a
rest=sorted(set(combinations(range(25),2))-edges-set(base))
assert len(rest)==180
for e,t in zip(rest,range(137,317),strict=True):base[e]=t
R=64000;H=320
def table(b):
    M=dict(base)
    for i,m in enumerate(marks):
        for j,e in enumerate(m):M[e]=100+4*i+(i^j^b)
    assert len(M)==len(set(M.values()))==300
    return [[0 if u==w else R+M[pair(u,w)] for w in range(25)] for u in range(25)]
def coords(M):
    B=(R+H)**2;rem=[B]*25
    rows=[{} for i in range(25)]
    ptr=0
    def block(z,V):
        nonlocal ptr
        assert z>=0
        t=1
        while z:
            for i in range(2*(z%4)):
                for u in V:rows[u][ptr]=t
                ptr+=1
            z//=4;t*=2
    for u,w in combinations(range(25),2):
        z=B-M[u][w]**2
        rem[u]-=z;rem[w]-=z
        block(z,[u,w])
    for u,x in enumerate(rem):block(x,[u])
    for u,w in combinations(range(25),2):
        S=set(rows[u])|set(rows[w])
        assert sum((rows[u].get(j,0)-rows[w].get(j,0))**2 for j in S)==4*M[u][w]**2
    return rows,ptr
def main():
   out=Path(__file__).resolve().parent
   X,Y=table(0),table(1)
   assert sorted(d for a in X for d in a)==sorted(d for a in Y for d in a)
   assert max(abs(a-b) for x,y in zip(X,Y) for a,b in zip(x,y))==1
   for i,M in enumerate((X,Y)):
       coords2,dim=coords(M)
       print(i,dim,len(M))
       if '--write' in sys.argv:
           with (out/f'cloud-{i}.csv').open('w',newline='') as f:
               csv.writer(f).writerows(M)
           (out/f'cloud-{i}-sparse.json').write_text(json.dumps(dict(denominator=2,dim=dim,row=coords2)),encoding='utf8')
if __name__=='__main__':main()
