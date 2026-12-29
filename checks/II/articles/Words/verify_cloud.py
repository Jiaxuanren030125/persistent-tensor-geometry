"""Exact small examples of the intrinsic Rips realization in Words.tex.

The source complexes are graded graphs. The comparison checks every
comparable pair of listed grades on H_1 over F_2, including ranks of
inclusion maps computed from cycles modulo boundaries. Also check the
rational LDL and binary sum-of-squares coordinate procedure.
"""
from fractions import Fraction as F
from itertools import combinations,product
import json


def bitrank(vs):
    piv={}
    for v in vs:
        while v:
            i=v.bit_length()
            if i in piv:
                v^=piv[i]
            else:
                piv[i]=v
                break
    return len(piv)


def complex_data(vertices,edges,n,flag):
    """Return a basis of binary cycles and a spanning set of boundaries."""
    def e(x,y):
        return 1 << (min(x,y)*n+max(x,y))
    pairs=set(edges)
    seen={i:{i:0} for i in vertices}
    cs=[]
    for i,j in sorted(pairs):
        if i in seen[j]:
            cs.append(seen[j][i]^e(i,j))
        else:
            new=[]
            for a,v in seen[i].items():
                for b,w in seen[j].items():
                    new.append((a,b,v^e(i,j)^w))
            for a,b,p in new:
                seen[a][b]=seen[b][a]=p
    assert len(cs)==bitrank(cs)
    boundaries=[]
    if flag:
        for x,y,z in combinations(sorted(vertices),3):
            if (x,y) in pairs and (x,z) in pairs and (y,z) in pairs:
                boundaries.append(e(x,y)^e(x,z)^e(y,z))
    assert bitrank(cs+boundaries)==len(cs)
    return cs,boundaries


def inclusion_rank(a,b):
    return bitrank(a[0]+b[1])-bitrank(b[1])


def gram(D):
    n=len(D)-1
    G=[[F(D[x][n]**2+D[y][n]**2-D[x][y]**2,2) for y in range(n)] for x in range(n)]
    L=[[F(int(i==j)) for j in range(n)] for i in range(n)]
    d=[]
    for i in range(n):
        v=G[i][i]-sum(d[k]*L[i][k]**2 for k in range(i))
        assert v>0
        d.append(v)
        for j in range(i+1,n):
            L[j][i]=(G[i][j]-sum(d[k]*L[i][k]*L[j][k] for k in range(i)))/v
    H=[[] for _ in range(n+1)]
    blocks=[]
    for i,v in enumerate(d):
        num=v.numerator*v.denominator
        roots=[]
        for b in range(num.bit_length()):
            if (num>>b)&1:
                roots.extend([F(1<<(b//2),v.denominator)]*(1+(b%2)))
        sq=sum(a*a for a in roots)
        assert sq==v
        blocks.append(sq)
        for j in range(n):
            H[j].extend([L[j][i]*a for a in roots])
        H[n].extend([F(0)]*len(roots))
    L.append([F(0)]*n)
    for i,j in combinations(range(n+1),2):
        # Exact expanded coordinates, grouped by their rational LDL column.
        result=sum((a-b)**2*c for a,b,c in zip(L[i],L[j],blocks))
        assert result==D[i][j]**2
    assert sum((a-b)**2 for a,b in zip(H[n-1],H[n-2]))==D[n-1][n-2]**2
    return len(H[0])


def one_test(edges,mean,pad):
    n0=1+max(max(e) for e in edges)
    faces={(x,):(x%2,x%3) for x in range(n0)}
    for k,(i,j) in enumerate(edges):
        faces[(i,j)]=(2+(k%3),2+((2*k)%3))
    sample=[]
    grade=[]
    for f,g in faces.items():
        for coords in product([1,2],repeat=len(f)):
            if 2 not in coords:
                continue
            sample.append(tuple(coords[f.index(i)] if i in f else 0 for i in range(n0)))
            grade.append(g)
    m=len(sample)
    n=m+pad
    W=5
    T=10000*(n+1)**2
    shift=F(2*n*T,n+1)+4*W if mean else F(2*T+4*W)
    D=[[0]*(n+1) for _ in range(n+1)]
    for i,j in combinations(range(n),2):
        if i<m and j<m:
            dist=max(abs(x-y) for x,y in zip(sample[i],sample[j]))
            D[i][j]=D[j][i]=max(2*T+2*grade[i][0],2*T+2*grade[j][0],(T+W)*dist)
        else:
            D[i][j]=D[j][i]=2*(T+W)
    for i in range(n):
        b=grade[i][1] if i<m else 0
        if mean:
            x=(n+1)*(shift+b)-sum(D[i][:n])
        else:
            x=shift+b
        assert x.denominator==1 and x>2*(T+W)
        D[i][n]=D[n][i]=int(x)
    scores=[F(sum(row),len(row)) if mean else F(max(row)) for row in D]
    assert [s-shift for s in scores[:-1]]==[g[1] for g in grade]+[0]*pad
    assert max(map(max,D)) <= F(1001,1000)*2*T
    coords=gram(D)
    grade_pairs=list(product(range(-1,7),repeat=2))
    # The terminal region can be tested in one extra slice after all edges.
    grade_pairs.extend((max(map(max,D)),z) for z in range(-1,7))
    source={}
    target={}
    for t,z in grade_pairs:
        # The sample implements the terminal truncation of the graded
        # graph. Unlike the article's presented modules, a bare toy graph
        # may still have cycles above W. Add the full simplex at W. This
        # keeps inclusions of chain groups while its H_1 becomes zero.
        live=[f for f,(l,b) in faces.items() if l<=t and b<=z]
        source[t,z]=complex_data({f[0] for f in live if len(f)==1},
                                 [f for f in live if len(f)==2],n0,False) if t<W else complex_data(
                                     set(range(n0)),combinations(range(n0),2),n0,True)
        vert={i for i,s in enumerate(scores) if s<=z+shift}
        links=[(i,j) for i,j in combinations(sorted(vert),2) if D[i][j]<=2*(T+t)]
        target[t,z]=complex_data(vert,links,n+1,True)
    cnt=nonzero=0
    for a,b in product(grade_pairs,repeat=2):
        if a[0]<=b[0] and a[1]<=b[1]:
            r1=inclusion_rank(source[a],source[b])
            r2=inclusion_rank(target[a],target[b])
            assert r1==r2,(a,b,r1,r2)
            cnt+=1
            nonzero+=int(r1>0)
    return dict(cloud_size=n+1,coordinates=coords,inclusion_tests=cnt,positive_ranks=nonzero,
                statistic='mean' if mean else 'maximum')


if __name__=='__main__':
    graphs=[([(0,1),(1,2),(2,3),(0,3)],2), ([(0,1),(1,2),(2,3),(0,3),(0,2)],0)]
    print(json.dumps([one_test(es,mean,pad) for es,pad in graphs for mean in (False,True)],indent=2))
