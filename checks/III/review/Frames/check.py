"""Small exact checks of REPORT.md, Sections 6-8 and 11.
Run with python -B check.py. No external dependencies or output files.
"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import prod
from random import Random


def omit(x, i):
    return x[:i] + x[i+1:]


def solve(rows, n, p):
    """Solve an augmented matrix over the prime field, taking free entries zero."""
    piv = {}
    for x in rows:
        for i, a in enumerate(x[:n]):
            a = x[i] % p
            if not a:
                continue
            if i not in piv:
                piv[i] = [v * pow(a, -1, p) % p for v in x]
                break
            x = [(v - a*w) % p for v, w in zip(x, piv[i])]
        else:
            assert x[-1] % p == 0
    sol = [0] * n
    for i in sorted(piv, reverse=True):
        sol[i] = (piv[i][-1] - sum(a*b for a,b in zip(sol,piv[i]))) % p
    return sol


def check(p, L, exhaustive, marked=False):
    # Regular units, their a-images, their b-images, then one or two 2D modules.
    n = 3*L + 2 + 2*marked
    K = L + 1 + marked
    top = 3*L
    old = L + marked
    cutoff = top+2 if marked else L
    rng = Random(1849 + L)
    @cache
    def weights(B, D):
        if all(i < old for i in D):
            return {D:1}
        pool = tuple(i for i in range(old) if i not in B)
        cols = [x for x in permutations(pool,len(D))
                if all(a>=L or b<L for a,b in zip(D,x))]
        rows = []
        for i in range(len(D)):
            small = weights(B, omit(D,i))
            for y in permutations(pool,len(D)-1):
                rows.append([int(omit(x,i)==y) for x in cols] + [small.get(y,0)])
        sol = solve(rows, len(cols), p)
        assert all((sum(x*y for x,y in zip(row,sol))-row[-1]) % p == 0 for row in rows)
        return {x:c for x,c in zip(cols,sol) if c}

    def clean(d):
        return {x:c%p for x,c in d.items() if c%p}

    # Dual action of a or b on an active basis element. Row 0 is the unit.
    def dual(j,x):
        if j == 0:
            return x,1
        if x>=top:
            return (x-1,1 if j == 1 else p-1) if (x-top)%2 else (-1,0)
        return (x%L,1) if x//L == j else (-1,0)

    def marked_terms(x,y,terms):
        # The second 2D module is the extra copy. A marked destination is
        # available to 2D copies only. Pull back along 1->e0,a->e1,b->-e1.
        tag = lambda a: a%L if a<top else L+(a-top)//2
        cnt = Counter(tag(i) for i in x if i<cutoff)
        cnt.subtract(tag(i) for i in y if i<cutoff)
        B = tuple(sorted(i for i in cnt if cnt[i]))
        D = tuple(sorted({i for i in cnt if not cnt[i]}|{old}))
        for r in range(1,min(len(x),len(y))+1):
            for I in combinations([i for i,a in enumerate(x) if a>=cutoff],r):
                for J in combinations([j for j,b in enumerate(y) if b>=cutoff],r):
                    for phi,w in weights(B,D).items():
                        f = dict(zip(D,phi))
                        def moves(a,selected,active):
                            if a>=cutoff and not selected:
                                return [(a,1)]
                            dest = f.get(tag(a),tag(a))
                            if a<top:
                                return [(a-tag(a)+dest,1)]
                            row = (a-top)%2
                            if dest==L:
                                return [(top+row,1)]
                            result = [(row*L+dest,1)]
                            return result+[(2*L+dest,-1)] if active and row else result
                        rows = [moves(a,i in I,True) for i,a in enumerate(x)]
                        out_y = tuple(moves(b,j in J,False)[0][0] for j,b in enumerate(y))
                        for choice in product(*rows):
                            terms[tuple(u for u,c in choice),out_y] += w*prod(c for u,c in choice)

    @cache
    def G(x,y):
        terms = Counter({(x,y):1})
        if marked:
            marked_terms(x,y,terms)
            return clean(terms)
        extra = [i for i,b in enumerate(y) if b>=L]
        for r in range(1,min(len(extra),len(x))+1):
            for J in combinations(extra,r):
                for I in combinations(range(len(x)),r):
                    for t in set(permutations(y[j] for j in J)):
                        # a -> psi_i(a z_t), as coordinates on each regular summand
                        rows = [[(b,c) for b in range(3) for z,c in [dual(b,x[i])]
                                 if z==u] for i,u in zip(I,t)]
                        if not all(rows):
                            continue
                        tags = [v%L if v<top else -1 for v in x]
                        for i,u in zip(I,t):
                            tags[i] = u
                        cnt = Counter(i for i in tags if 0<=i<L)
                        cnt.subtract(i for i in y if i<L)
                        B = tuple(sorted(i for i in cnt if cnt[i]))
                        D = tuple(sorted({i for i in cnt if not cnt[i]}|set(t)))
                        for phi,w in weights(B,D).items():
                            f = dict(zip(D,phi))
                            out_y = tuple(f.get(u,u) if u<L or j in J else u
                                          for j,u in enumerate(y))
                            for choice in product(*rows):
                                out_x = [v-v%L+f.get(v%L,v%L) if v<top else v for v in x]
                                for i,u,(b,c) in zip(I,t,choice):
                                    out_x[i] = b*L+f[u]
                                terms[tuple(out_x),out_y] += w*prod(c for b,c in choice)
        return clean(terms)

    def act(key,i,j):
        a,b = key
        s,c = dual(j,a[i])
        return (a[:i]+(s,)+a[i+1:],b),c

    def swap(key,h,i):
        pair = list(key)
        a = pair[h]
        pair[h] = a[:i]+(a[i+1],a[i])+a[i+2:]
        return tuple(pair)

    counts = Counter()
    for c in range(K+1):
        for d in range(K+1-c):
            if exhaustive:
                samples = product(range(n),repeat=c+d)
            else:
                # Force many matched pairs, including repeated and distinct extra tags.
                samples = []
                for _ in range(120):
                    x = [rng.randrange(n) for i in range(c)]
                    y = [rng.randrange(n) for j in range(d)]
                    for i in range(min(c,d)):
                        if rng.randrange(3):
                            y[i] = x[i]
                    rng.shuffle(y)
                    samples.append(tuple(x+y))
                samples += [tuple([i]*(c+d)) for i in (0,L,n-2,n-1)]
            for z in samples:
                x,y = z[:c],z[c:]
                gx = G(x,y)
                assert gx[(x,y)] == 1
                assert all(sum(i>=cutoff for i in b)<sum(i>=cutoff for i in y)
                           for a,b in gx if (a,b)!=(x,y))
                counts["basis"] += 1
                for i,j in product(range(c),range(d)):
                    lhs = Counter()
                    for (a,b),w in gx.items():
                        if a[i]==b[j] and b[j]<cutoff:
                            lhs[omit(a,i),omit(b,j)] += w
                    rhs = G(omit(x,i),omit(y,j)) if x[i]==y[j] else {}
                    assert clean(lhs)==rhs, (p,L,x,y,i,j,lhs,rhs)
                    counts["contractions"] += 1
                for i,j in product(range(c),(1,2)):
                    lhs = Counter()
                    for key,w in gx.items():
                        out,t = act(key,i,j)
                        lhs[out] += w*t
                    out,t = act((x,y),i,j)
                    rhs = {u:w*t%p for u,w in G(*out).items()} if t else {}
                    assert clean(lhs)==rhs
                    counts["actions"] += 1
                for h,r in enumerate((c,d)):
                    for i in range(r-1):
                        lhs = {swap(key,h,i):w for key,w in gx.items()}
                        assert lhs == G(*swap((x,y),h,i))
                        counts["swaps"] += 1
    print(f"F_{p}, L={L}, K={K}, {marked=}, {exhaustive=}", dict(counts), flush=True)
    G.cache_clear()
    weights.cache_clear()


def exterior(p):
    def alt(x):
        out = Counter()
        for s in permutations(range(len(x))):
            sign = (-1)**sum(s[i]<s[j] for i in range(len(x)) for j in range(i))
            out[tuple(x[i] for i in s)] += sign
        return {a:c%p for a,c in out.items() if c%p}
    cases = 0
    for L in range(1,4):
        e = tuple(range(L))
        for x in product(range(L+2),repeat=L):
            coeff = alt(x).get(e,0)
            for v in (L,L+1):
                out = {a:c for a,c in alt(x+(v,)).items() if sum(i>=L for i in a)==1}
                rhs = {a:c*coeff%p for a,c in alt(e+(v,)).items()} if coeff else {}
                assert out==rhs
                cases += 1
    print(f"F_{p}, exterior identities {cases}", flush=True)


def pencils():
    """All 2 by 2 F2 pencils, independently classified by row/column changes."""
    V = set(range(4))
    matrices = [(0,a,b,a^b) for a,b in product(V,repeat=2)]
    units = [A for A in matrices if len(set(A))==4]
    def tr(A):
        x,y = (A[1]&1) | ((A[2]&1)<<1), (A[1]>>1) | (A[2]&2)
        return (0,x,y,x^y)
    def right(A,B):
        return tuple(sum(A[x[0]]==0 and B[x[-1]]==0 and
                         all(A[v]==B[u] for u,v in zip(x,x[1:]))
                         for x in product(V,repeat=t+1)) for t in range(3))
    def finite(A,B):
        rel = [(x,y) for x,y in product(V,repeat=2) if B[x]==A[y]]
        D,N = V,{0}
        for _ in range(2):
            D,N = {x for x,y in rel if y in D},{y for x,y in rel if x in N}
        bar = {x:min(x^z for z in D&N) for x in D}
        graph = {(bar[x],bar[y]) for x,y in rel if x in D and y in D}
        T = dict(graph)
        assert set(T)==set(bar.values()) and len(T)==len(graph)
        data = [len(T)]
        for z in (0,1):
            op = {x:bar[y^(z*x)] for x,y in T.items()}
            data += [sum(op[x]==0 for x in T),sum(op[op[x]]==0 for x in T)]
        return tuple(data)
    seen,classes = {},set()
    for A,B in product(matrices,repeat=2):
        sig = (right(A,B),right(tr(A),tr(B)),finite(A,B),finite(B,A))
        orbit = min(tuple(Q[M[P[i]]] for M in (A,B) for i in (1,2))
                    for P,Q in product(units,repeat=2))
        assert seen.setdefault(sig,orbit)==orbit
        classes.add(orbit)
    assert len(seen)==len(classes)
    print("F_2 pencils", len(matrices)**2, "strict classes", len(classes), flush=True)


if __name__ == "__main__":
    pencils()
    for prime in (2,3):
        exterior(prime)
        check(prime,3,True)
        check(prime,5,False)
        check(prime,2,True,True)
        check(prime,4,False,True)
