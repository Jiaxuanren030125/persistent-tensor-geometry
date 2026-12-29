"""Independent discrete-grid check of M5-M7. No external libraries."""
from itertools import product, permutations
from random import Random
from collections import Counter
from math import inf
import json

def mask(diag,leg,x,y):
    # larger coordinate x, other y. The role does not appear on the wrong strip.
    h,n,masks=diag
    if x>h or y>h or x<=0: return 0
    if y>0: return (1<<n)-1
    return sum((1<<i) for i,rows in enumerate(masks)
               if any(x>a and y>b for a,b in rows[leg]))

def positions(h,w):
    # Integral coordinates suffice for upper sets defined by strict integer tests.
    return list(product(range(1,w+1),range(-3*h-1,1)))

def digests(A):
    h,n,_=A
    return Counter(tuple(bool(mask(A,l,x,y)&(1<<i))
                         for l in (0,1) for x,y in positions(h,h))
                   for i in range(n))

def paired(A,B,l,d,w):
    return set((mask(A,l,x,y),mask(B,l,x+d,y+d)) for x,y in positions(A[0],w))

def directed(A,B,d,r):
    h,n,_=A
    if 2*d>=h: return True
    top=(1<<n)-1
    unions=[]
    for l in (0,1):
        base=paired(A,B,l,d,h-2*d)
        # A central point can make any list universal. This is the same as
        # using the empty list and costs fewer samples.
        u={(top,top):0}
        g={(0,0)}
        for j in range(1,r+1):
            g={(a|c,b|e) for a,b in g for c,e in base}
            for p in g: u.setdefault(p,j)
        unions.append(u)
    return all((a&c).bit_count()<=(b&e).bit_count()
               for (a,b),j in unions[0].items() for (c,e),k in unions[1].items()
               if j+k<=r)

def D(A,B):
    h,n,_=A
    for d in range(h+1):
        edges={(i,j) for i in range(n) for j in range(n)}
        for l in (0,1):
            for src,dst,rev in ((A,B,False),(B,A,True)):
                for a,b in paired(src,dst,l,d,h-d):
                    for i,j in list(edges):
                        x,y=(j,i) if rev else (i,j)
                        if a&(1<<x) and not b&(1<<y): edges.remove((i,j))
        if any(all((i,j) in edges for i,j in enumerate(p))
               for p in permutations(range(n))): return d
    raise AssertionError('No matching at H')

def diagram(h,n,rng,early):
    def leg():
        a=[(rng.randrange(h),rng.randrange(-2*h,1)) for i in range(rng.randrange(1,5))]
        if early: a.append((h//2,-inf))
        return a
    return h,n,[(leg(),leg()) for i in range(n)]

def main():
    rng=Random(879101)
    total=0
    results={}
    h=10
    for early,same in product((False,True),repeat=2):
        informative=0
        for n in (2,3,4,5):
            r=n.bit_length()
            for _ in range(15):
                A=diagram(h,n,rng,early)
                if not same: B=diagram(h,n,rng,early)
                else:
                    tx=[u for u,v in A[2]]
                    ty=[v for u,v in A[2]]
                    rng.shuffle(ty)
                    B=(h,n,list(zip(tx,ty)))
                e=next(d for d in range(h//2+1)
                       if directed(A,B,d,r) and directed(B,A,d,r))
                d=D(A,B)
                assert (e==0)==(digests(A)==digests(B))
                K=(n if same else 2*n)-int(early)
                assert e<=min(h//2,d)<=K*e,(e,d,K,A,B)
                total+=1
                informative+=int(0<e<h//2)
        results[f'early={early},same={same}']=informative
    print(json.dumps({'cases':total,'interior_integer_erosions':results},sort_keys=True))

if __name__=='__main__':
    main()
