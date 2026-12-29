"""Exact checks for Corollary 6.4 in PruningGrowth.
Distances in the Rips table are integer. Tests use only standard Python.
"""
from itertools import combinations,product
from collections import Counter
import sys
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
from certificate import hom

def run(B,P):
    b=len(B);n=1+b*b*(2*P+1)
    D=max(map(max,B))
    W=(11+10*b)*D
    C=9*n*W
    def id(i,h,a):return 1+(i*b+h)*(2*P+1)+a
    def cloud(i):
        M=[[0 if x==y else C+W for x in range(n)] for y in range(n)]
        def e(x,y,d):
            assert x!=y and M[x][y]==C+W
            M[x][y]=M[y][x]=d
        for j,h in product(range(b),repeat=2):
            birth=C+10*(h+1)*D
            death=birth+4*D+B[j][h]
            r=id(j,h,2*P)
            e(0,r,death)
            for a in range(2*P):
                m=id(j,h,a)
                e(m,0,C)
                e(r,m,birth)
                step=P if i==j else 2*P
                d=a+1 if (a+1)%step else a+1-step
                e(m,id(j,h,d),C)
        return M
    M=[cloud(i) for i in range(b)]
    tests=0
    for i,j in combinations(range(b),2):
        sigma=list(range(n))
        for h,a in product(range(b),range(2*P+1)):
            x=id(i,h,a);y=id(j,h,a)
            sigma[x],sigma[y]=y,x
        assert all(sorted(M[i][x])==sorted(M[j][x]) for x in range(n))
        assert max(abs(M[i][x][y]-M[j][sigma[x]][sigma[y]]) for x in range(n) for y in range(n))==B[i][j]
        tests+=n*n
    topo=0
    for i in range(b):
        for h in range(b):
            birth=C+10*(h+1)*D;length=4*D+B[i][h]
            for t in [birth-1,birth,birth+length-1,birth+length]:
                assert hom(M[i],t)[1]==int(birth<=t<birth+length)
                topo+=1
    return (n,tests,topo)
if __name__=='__main__':
    cases=[[[0,3],[3,0]], [[0,1,3],[1,0,2],[3,2,0]],[[0,5,4,3],[5,0,2,2],[4,2,0,3],[3,2,3,0]]]
    print([run(M,4) for M in cases])
