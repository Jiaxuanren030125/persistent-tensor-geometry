"""Exact verification of the finite labels in Phases.tex, independent of topology.
Times are integers in units of 1/n. Each tested comparison preserves the mesh.
"""
from collections import Counter
from itertools import product
import json

def test(n):
    stats=Counter()
    k=3*n
    L,R="L","R"
    P=[("p",i) for i in range(k+1)]
    Q=[("n",i) for i in range(k+1)]
    paths=[[L]+p+[R] for p in [P,Q]]
    pairs=[(a,b) for path in paths for a,b in zip(path,path[1:])]
    X={L:(0,8*n),R:(10*n,18*n)}
    Y={L:(n,9*n),R:(11*n,19*n)}
    for i,(p,q) in enumerate(zip(P,Q)):
        z=4*n+2*i
        X[p]=(z,z+2*n);X[q]=(z+2*n,z+4*n)
        Y[p]=Y[q]=(z+n,z+3*n)
    def exists(D,i,t):return D[i][0]<=t<D[i][1]
    def mark(D,a,b,t):
        if t<max(D[a][0],D[b][0]):return (0,0)
        sign=-1 if D is X and (a,b)==(Q[-1],R) else 1
        return (int(exists(D,a,t)),sign*int(exists(D,b,t)))
    phases=set()
    for D,offset in [(X,0),(Y,n)]:
        for a,b in D.values():
            for v in a,b:phases.add((v-offset)%(2*n))
    assert phases==set(range(0,2*n,2))
    def f(D,i,t,s):
        dest=Y if D is X else X
        if not exists(D,i,t) or not exists(dest,i,t+s):return 0
        if D is X:return 0 if i in Q else 1
        if i in P:return 0
        if s==n and i==R:return -1
        if s!=n and i==Q[-1]:return -1
        return 1
    for s in n,3*n-2:
        for D,E in [(X,Y),(Y,X)]:
            for t in range(-1,21*n+1):
                signs=set()
                for j in D:
                    val=f(D,j,t,s)
                    # Test naturality from grade t to t+1.
                    assert val*exists(E,j,t+1+s)==f(D,j,t+1,s)*exists(D,j,t)
                    u=val*f(E,j,t+s,s)
                    ret=exists(D,j,t) and exists(D,j,t+2*s)
                    if ret:
                        assert abs(u)==1
                        signs.add(u)
                    else:assert u==0
                    stats["coordinate_squares"]+=1
                if s==n:assert len(signs)<=1
                else:assert signs<={1}
                for a,b in pairs:
                    x,y=mark(D,a,b,t); u,v=mark(E,a,b,t+s)
                    xf,yf=x*f(D,a,t,s),y*f(D,b,t,s)
                    assert any((u*j-xf)%3==0 and (v*j-yf)%3==0 for j in range(3))
                    stats["line_inclusions"]+=1
    # Lower-bound tests need only the extremal shifts on each mesh cell.
    for s in range(n,3*n-2):
        for D,E,path in [(X,Y,paths[0]),(Y,X,paths[1])]:
            for a,b in zip(path,path[1:]):
                source=max(D[a][0],D[b][0])
                assert all(mark(D,a,b,source)) and all(mark(E,a,b,source+s))
                stats["forced_equalities"]+=1
        assert 2*s<8*n and 10*n+2*s<18*n
        assert not any((u*v)%3==1 and (-u*v)%3==1 for u,v in product(range(3),repeat=2))
        stats["contradictory_returns"]+=1
    return stats

if __name__=="__main__":
    res={n:test(n) for n in range(2,21)}
    print(json.dumps(dict(examples=res,totals=sum(res.values(),Counter())),indent=2))
