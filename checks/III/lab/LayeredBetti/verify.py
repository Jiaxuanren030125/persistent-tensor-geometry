"""Exact finite checks of Signed, Section 4. No tolerance or random seed."""
from itertools import permutations
from math import prod

def layer(m):
    a=[]; b=[]
    H=2*m*m+1
    for j in range(1,m+1):
        s=1 if j%2==0 else -1
        x=(1+s*(2*j-1))//2
        y=1-x
        a.append((x,H*j))
        b.append((y,H*j))
        assert x%2==0 and y%2==1 and abs(x-y)==2*j-1
        assert sorted(u for u,v in a+b)==list(range(1-j,j+1))
        assert all(abs(u-v)==1 for u,v in zip(sorted(q[0] for q in a),sorted(q[0] for q in b)))
        assert abs(sum(u for u,_ in a)-sum(u for u,_ in b))==j
    assert sum(abs(u-v) for (u,_),(v,_) in zip(a,b))==m*m
    return a,b

def cost(a,b,p):
    return sum(abs(u-v)**p+abs(h-j)**p for (u,h),(v,j) in zip(a,b))

for m in range(1,76):
    a,b=layer(m)
    for p in [1,2,3,5]:
        expected=sum((2*j-1)**p for j in range(1,m+1))
        assert cost(a,b,p)==expected
        if m<=7:
            assert min(cost(a,order,p) for order in permutations(b))==expected
print('All layered prefix counts through 75 and four cost exponents passed.')
print('Checked all permutations through size seven.')
