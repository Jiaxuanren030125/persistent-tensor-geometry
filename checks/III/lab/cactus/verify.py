"""Small exact probes for the simultaneous cycle-ratio test in Trees.

All calculations are in F_7. Fresh indeterminates in the proof can be replaced
here by a fixed coefficient outside the finite set of resonances under test.
"""
from functools import lru_cache
from itertools import product
P = 7

def rank(rows):
    pivots = {}
    for row in rows:
        while any(row):
            i = next(k for k, x in enumerate(row) if x)
            if i not in pivots:
                t = pow(row[i], -1, P)
                pivots[i] = [(x*t) % P for x in row]
                break
            row = [(u-row[i]*v) % P for u, v in zip(row, pivots[i])]
    return len(pivots)

def square(x, y, z, w):
    return ((x,z),(x,w),(y,z),(y,w))

def audit(cycles, extra):
    edges = tuple(e for cycle in cycles for e in cycle) + tuple(extra)
    assert len(edges)==len(set(edges))
    rows = 1+max(x for x,y in edges)
    cols = 1+max(y for x,y in edges)
    chosen = [edges.index(cycle[0]) for cycle in cycles]
    n = len(chosen)
    @lru_cache(None)
    def difference(values):
        weight = [1]*len(edges)
        for i, a in zip(chosen, values):
            weight[i]=a
        result=0
        for m in range(1<<len(edges)):
            a=[[0]*cols for _ in range(rows)]
            for j,(x,y) in enumerate(edges):
                if m>>j & 1:
                    a[x][y]=weight[j]
            result+=(-1)**(len(edges)-m.bit_count())*rank(a)
        return result
    for cycle in cycles:
        assert len(cycle)==4
    sign=None
    cases=0
    for true in product((1,2),repeat=n):
        for target in product((1,2),repeat=n):
            ratio = [v*pow(t,-1,P)%P for v,t in zip(true,target)]
            answer=0
            for spec in product((0,1),repeat=n):
                values=tuple(a if s else 3*a%P for a,s in zip(ratio,spec))
                assert all(v!=1 for v,s in zip(values,spec) if not s)
                answer+=(-1)**sum(spec)*difference(values)
            if true==target:
                assert abs(answer)==1
                if sign is None: sign=answer
                assert answer==sign
            else: assert answer==0
            cases+=1
    print('cycles', n, 'edges',len(edges),'cases',cases,'sign',sign,'rank differences',difference.cache_info().currsize)
    return cases

first=square(0,1,0,1)
total=0
for cycles,bridges in [
    ((first,),[(1,2),(2,2),(3,2)]),
    ((first, square(0,2,2,3)),[]),
    ((first, square(2,3,1,2)),[]),
    ((first, square(2,3,2,3)),[(0,3)]),
    ((first, square(2,3,3,4)),[(1,2),(2,2),(3,5)]),
]:
    total+=audit(cycles,bridges)
assert total==68
print('Exact joint cycle-ratio tests passed',total)
