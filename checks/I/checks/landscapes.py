"""Check finite 1-D persistence diagrams with small integer endpoint grids."""
from itertools import combinations_with_replacement, combinations, product
from fractions import Fraction
from collections import Counter

def landscape(d, grid):
    return tuple(z for t in range(2*grid+1)
                 for z in sorted([max(0,min(t-2*x,2*y-t)) for x,y in d],reverse=True))

def match(a,b,r):
    if not a:
        return all(y-x<=r for x,y in b)
    x,y=a[0]
    if y-x<=r and match(a[1:],b,r):
        return True
    return any(2*max(abs(x-i),abs(y-j))<=r and match(a[1:],b[:k]+b[k+1:],r)
               for k,(i,j) in enumerate(b))

def check(grid,n):
    endpoint=list(combinations(range(grid+1),2))
    data=[]
    for m in range(n+1):
        for d in combinations_with_replacement(endpoint,m):
            ls=landscape(d+((0,0),)*(n-m),grid)
            data.append((d,ls,tuple(tuple(sorted(p)) for p in zip(*d))))
    same=0
    for (a,la,ma),(b,lb,mb) in combinations(data,2):
        e=max(abs(x-y) for x,y in zip(la,lb))
        m=max(len(a),len(b))
        assert e>0 and match(a,b,e*(2*m-1))
        if ma==mb:
            same+=1
            assert match(a,b,e*(m-1))
    return grid,n,len(data),len(data)*(len(data)-1)//2,same

if __name__=='__main__':
    for pars in [(5,2),(4,3),(3,4)]:
        print(check(*pars))
