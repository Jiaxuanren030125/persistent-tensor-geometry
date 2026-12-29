"""Finite sanity checks for review/metric.md. Standard library only."""
from itertools import combinations, product
from collections import Counter
import json

def dist(x,y):
    return max(abs(x[i]-y[i]) for i in (0,1))

def feasible(a,b,r):
    m = {}
    def visit(i,seen):
        for j,y in enumerate(b):
            if j not in seen and dist(a[i], y) <= r:
                seen.add(j)
                if j not in m or visit(m[j], seen):
                    m[j]=i
                    return True
        return False
    return len(a)==len(b) and all(visit(i,set()) for i in range(len(a)))

def counts(p,x,y):
    return sum(u<x and v<y for u,v in p)

def erosion(a,b,H,r):
    if r*2>=H:
        return True
    g=[*range(1,H-2*r+1),H+1]
    return all(counts(p,x,y)<=counts(q,x+r,y+r)
               for p,q in ((a,b),(b,a)) for x in g for y in g)

def examples(n,same,edge):
    if same:
        L=n if edge else n-1
        H=4*L
        t=H-L if edge else L
        common=[(t+i,0) for i in range(1,n-1)]
        return (common+[(t,t),(t+L,t+L)],common+[(t,t+L),(t+L,t)],H,L)
    L=2*n if edge else 2*n-1
    H=4*L
    t=H-L if edge else 0
    # Here both coordinates of the entire example are translated.
    a=[(t+2*i-1,t+1) for i in range(1,n)]+[(t+L,t+L)]
    b=[(t+2*i,t) for i in range(1,n)]+[(t,t+2*n-2)]
    return a,b,H,L

def threshold_tests():
    tested=0
    for same,edge in product((False,True),repeat=2):
        for n in range(1+int(same),16):
            a,b,H,L=examples(n,same,edge)
            assert len(a)==len(b)==n
            assert max(map(max,a+b))<=H
            assert edge or max(map(max,a+b))<=H/2
            assert not same or all(Counter(x[i] for x in a)==Counter(y[i] for y in b) for i in (0,1))
            assert not feasible(a,b,L-1) and feasible(a,b,L)
            assert not erosion(a,b,H,0) and erosion(a,b,H,1)
            tested+=1
    return tested

def parity_tests():
    tested=0
    for n in range(1,121):
        m=n.bit_length()
        p=(m+1)//2
        parity=[[s for s in product((0,1),repeat=m) if sum(s)%2==i]
                +[(0,)*m]*(n-2**(m-1)) for i in (0,1)]
        # Every smaller proper projection is a projection of an (m-1)-projection.
        for S in combinations(range(m),m-1):
            a,b=[Counter(tuple(row[i] for i in S) for row in P) for P in parity]
            assert a==b
        a,b=[sum(any(row[:p]) and (p==m or any(row[p:])) for row in P) for P in parity]
        assert abs(a-b)==1
        assert Counter(parity[0])!=Counter(parity[1])
        tested+=1
    return tested

if __name__=='__main__':
    print(json.dumps({'threshold_examples':threshold_tests(),
                      'parity_examples':parity_tests()},sort_keys=True))
