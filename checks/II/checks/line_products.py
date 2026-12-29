"""Finite regression tests for line products over prime fields.
Uses actual tensor columns, not symmetric coinvariants.
"""
from itertools import permutations,product,combinations
from collections import Counter
from math import comb
import json
def dim(cols,p):
    piv={}
    for x in cols:
        v=list(x)
        for i in range(len(v)):
            a=v[i]%p
            if not a:continue
            if i not in piv:
                t=pow(a,-1,p);piv[i]=[(z*t)%p for z in v]
                break
            v=[(z-a*y)%p for z,y in zip(v,piv[i])]
    return len(piv)
def kr(seq,p):
    v=(1,)
    for x,y in seq:v=tuple((z*t)%p for z in v for t in (x,y))
    return v
def cols_for(params,p):
    return [kr(z,p) for z in zip(*params)]
def frames(k,p):
    for z in permutations(range(2,p),k-3):
        yield ((1,0),(0,1),(1,1))+tuple((1,x) for x in z)
def test(k,p):
    opts=list(frames(k,p))
    opts=opts[:3]
    assert len(opts)>=2
    n=k-2
    ct=Counter()
    for a in product(range(len(opts)),repeat=n):
        cols=cols_for([opts[i] for i in a],p)
        assert dim(cols,p)==(k-1 if len(set(a))==1 else k)
        ct['tensor_lists']+=1
        for i in range(k):
            assert dim(cols[:i]+cols[i+1:],p)==k-1
            ct['deleted_columns']+=1
        assert dim(cols_for([opts[i] for i in a]+[opts[0]],p),p)==k
    x=[1,1,-2] if len(opts)==3 else [1,-1]
    assert sum(x)==0
    term=sum(q**n for q in x)
    if len(x)==3 or k%2==0:assert term!=0
    if k%2:
        for sub in combinations(range(k),k-1):
            # A retained fourth point differs on at least one restriction.
            if all(i in sub for i in range(3)) and any(opts[0][j]!=opts[1][j] for j in sub):
                assert (k-1)%2==0
                break
        else:raise AssertionError(k)
    return dict(k=k,prime=p,expected_pair_index=k-1 if k%2==0 else k-2,**ct)
if __name__=='__main__':
    print(json.dumps([test(k,p) for p in (5,7) for k in range(4,p+2)],indent=2))
