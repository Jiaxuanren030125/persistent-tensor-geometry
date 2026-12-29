"""Independent test of the planar extremizers by explicit projective covers."""
from itertools import combinations, permutations, product
from collections import Counter
from check import presentation, resolution, ker, unit, bound, below

def reps(n,p):
    # Quotient each nonzero column by its own projective scalar.
    return [x for x in product(range(p),repeat=n) if next((v for v in x if v),0)==1]

def condition(s,t,w,p):
    g=len(s);m=len(t)
    if ker(w,p):return False
    for u in (s,t):
        if any(below(a,b) or below(b,a) for a,b in combinations(u,2)):return False
    if any(not below(a,b) for a in s for b in t):return False
    for i in range(g):
        for i2 in range(i+1,g+1):
            u=[unit(g,l) for l in range(i,i2)]
            for j in range(m):
                for j2 in range(j+1,m+1):
                    # Both lists are independently ordered by their first coordinate.
                    if len(ker(u+list(w[j:j2]),p))!=max(0,i2-i+j2-j-g):
                        return False
    return True

def audit(g,p):
    m=2
    counts=Counter()
    vectors=reps(g,p)
    for W in permutations(vectors,m):
        assert not ker(W,p)
        for sy in permutations(range(g)):
            s=list(zip(range(g),sy))
            for ty in permutations(range(g,g+m)):
                t=list(zip(range(g,g+m),ty))
                x=presentation(s,t,list(W),p)
                ordinary=resolution(x,False)
                assert ordinary==(g,m)
                observed=sum(resolution(x))
                expected=bound(g+m)
                ok=condition(s,t,W,p)
                assert observed<=expected and (observed==expected)==ok,(s,t,W,observed,expected,ok)
                counts[observed]+=1
    assert counts[bound(g+m)]>0
    print('G, r, p',g,m,p,'trials',sum(counts.values()),'distribution',sorted(counts.items()))
    return sum(counts.values())
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    print('Verified classification on',sum(audit(g,3) for g in (2,3)),'projective column and order configurations.')
