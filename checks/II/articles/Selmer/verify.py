"""Independent finite tests for Selmer.tex. Run python -B verify.py.
Only the standard library is used. These tests do not perform Selmer descent.
"""
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, isqrt
from random import Random


def signed(a, b=1):
    if not b % 389:
        return 0
    return ((a*pow(b, -1, 389)+194)%389)-194


def cusp(num, den):
    # Bottom rows of consecutive convergents (Manin expansion).
    old, now, sign = 1, 0, -1
    while den:
        a, rem = divmod(num,den)
        num,den = den,rem
        old,now = now,a*now+old
        yield signed(sign*old, now)
        sign = -sign


def sym_data():
    rels = []
    for t in range(389):
        rels.extend([(signed(t),signed(-1,t)),
                     (signed(t),signed(-t-1,t),signed(-1,t+1))])
    for t in range(1,195):
        rels.append((*cusp(1,t),*cusp(1,t),*cusp(2,t),*cusp(1,2*t),*cusp(t+1,2*t)))
    # Use reverse column order and integer rows to avoid reproducing the source solver.
    piv = {}
    for line in rels:
        D = Counter()
        for x in line:
            if x:
                D[abs(x)] += 1 if x>0 else -1
        D = {t:v for t,v in D.items() if v}
        while D:
            j = max(D)
            if j not in piv:
                piv[j]=D
                break
            R=piv[j]
            N={t:R[j]*D.get(t,0)-D[j]*R.get(t,0) for t in D.keys()|R.keys()}
            d=gcd(*N.values()) or 1
            D={t:v//d for t,v in N.items() if v}
    assert len(piv)==193
    M={0:Fraction(0)}
    for j in range(1,195):
        M[j]=(-sum((M[t]*v for t,v in piv[j].items() if t!=j), Fraction(0))/piv[j][j]
              if j in piv else Fraction(1))
        M[-j]=-M[j]
    # Normalize by the first of the four cusp values at denominator 8.
    norm=sum(M[t] for t in cusp(1,8))
    assert norm and all((v/norm).denominator==1 for v in M.values())
    M={t:int(v/norm) for t,v in M.items()}
    assert M[193]==2
    assert [sum(M[t] for t in cusp(j,8)) for j in [1,3,5,7]]==[1,1,-1,-1]
    assert all(sum(M[t] for t in line)==0 for line in rels)
    return M


def mod_element(q,n,M):
    assert q% (2*n)==1 and all(q%d for d in range(2,isqrt(q)+1)) and q!=389
    # Validate the cyclic generator by walking the full residue group.
    g=2
    while True:
        t=g
        seen=[1]
        while t!=1:
            seen.append(t)
            t=t*g%q
        if len(seen)==q-1:break
        g+=1
    theta=[0]*n
    for i,b in enumerate(seen):
        theta[(-i)%n]+=sum(M[k] for k in cusp(q+4*b,4*q))
    assert sum(theta)==0
    # Independent quadratic-character point count.
    count=q+1
    for x in range(q):
        h=pow((x**3-4*x*x-32*x-16)%q,(q-1)//2,q)
        count+= -1 if h==q-1 else h
    return g,theta,count


def vp(x,p,bound=10**9):
    if not x:return bound
    v=0
    while x%p==0:
        x//=p
        v+=1
    return v


def primitive(theta,p,j):
    n=p**j
    phi=n-n//p
    a=[sum(theta[i::n]) for i in range(n)]
    # Shift by 1 before reducing by Phi_{p^j}(1+u).
    coeff=[sum(comb(i,h)*a[i] for i in range(h,n)) for h in range(n)]
    phi_poly=[sum(comb(i,h) for i in range(0,n,n//p)) for h in range(phi+1)]
    assert phi_poly[-1]==1 and phi_poly[0]==p
    for i in range(n-1,phi-1,-1):
        v=coeff.pop()
        for h,w in enumerate(phi_poly[:-1]):
            coeff[i-phi+h]-=v*w
    return min((h+phi*vp(v,p) for h,v in enumerate(coeff) if v),default=None)


def p_pieces(columns,n,p,bound=6):
    """The first bound dimensions of gr(cokernel) from elimination mod p^bound."""
    mod=p**bound
    a=[[x%mod for x in col] for col in columns]
    assert all(len(col)==n for col in a)
    vals=[]
    for k in range(n):
        val,i,j=min(((vp(a[i][j],p,bound),i,j)
                    for i in range(k,len(a)) for j in range(k,n)),default=(bound,k,k))
        if val>=bound:break
        vals.append(val)
        a[k],a[i]=a[i],a[k]
        if j!=k:
            for c in a:
                c[k],c[j]=c[j],c[k]
        z=p**val
        inv=pow(a[k][k]//z,-1,mod)
        for r in range(k+1,len(a)):
            assert a[r][k]%z==0
            v=(a[r][k]//z)*inv%mod
            if v:
                for s in range(k,n):
                    a[r][s]=(a[r][s]-v*a[k][s])%mod
                assert a[r][k]==0
    return tuple(n-sum(t<=i for t in vals) for i in range(bound))


def norm_det(t):
    # Determinant of multiplication on the prime cyclotomic quotient.
    n=len(t)-1
    a=[[Fraction(t[(i-j)%(n+1)]-t[n-j]) for j in range(n)] for i in range(n)]
    ans=1
    for i in range(n):
        k=next((k for k in range(i,n) if a[k][i]),None)
        if k is None:return 0
        if k!=i:a[k],a[i]=a[i],a[k]; ans=-ans
        pivot=a[i][i]
        ans*=pivot
        for j in range(i+1,n):
            c=a[j][i]/pivot
            a[j]=[x-c*y for x,y in zip(a[j],a[i])]
    assert ans.denominator==1
    return ans.numerator


def arithmetic():
    M=sym_data()
    assert all(mod_element(q,4,M)[1]==[x,0,-x,0] for q,x in [(41,9),(73,1),(97,0),(113,6)])
    assert mod_element(191,5,M)==(19,[0,0,0,0,0],188)
    norms={101:80, 401:300125, 1601:3125, 251:605, 1373:1600089127, 7547:107180983, 93983:1710329295749263}
    cases=[
      (5,2,101,106,(2,0,-2,-2,2),1),
      (5,2,401,424,(-28,0,28,21,-21),3),
      (5,2,1601,1677,(0,-10,15,-15,10),5),
      (5,3,251,274,(0,4,1,-1,-4),1),
      (7,3,1373,1375,(-31,3,42,-42,-3,31,0),1),
      (7,3,7547,7404,(-13,-14,14,13,2,0,-2),3),
      (7,3,93983,94158,(-165,34,338,-338,-34,165,0),5),
    ]
    for p,N,q,expected,t1,v in cases:
        n=p**N
        g,t,num=mod_element(q,n,M)
        first=tuple(sum(t[i::p]) for i in range(p))
        assert num==expected and num%p and first==t1
        assert norm_det(first)==norms[q] and vp(norms[q],p)==v
        assert [primitive(t,p,j) for j in range(1,N+1)]==[v]*N
        assert min((i for i in range(1,p)
                     if sum(comb(j,i)*first[j] for j in range(i,p))%p),default=p)==v
        print(f"Modular symbols p={p}, q={q}, N={N}, root={g}, #E={num}, first={first}, norm={norms[q]}, valuations={[v]*N}.")
        if n<=125:
            def cyclic(x):return [x[i:]+x[:i] for i in range(n)]
            y=p_pieces(cyclic(t),n,p)
            b=p_pieces(cyclic(t)+[[1]*n],n,p)
            if v<p:
                assert y==(v,)*N+(1,)*(6-N)
                assert b==(v,)*N+(0,)*(6-N)
            else:
                assert y==(5,5,1,1,1,1)
                assert b==(5,4,1,0,0,0)
            print(f"  First six graded dimensions of modular presentation: Y={y}, quotient={b}.")
    k,l=(1,5),(3,3)
    assert sum(k)==sum(l)==6 and len(k)==len(l)==2
    assert [sum(min(d,2) for d in L) for L in (k,l)]==[3,4]


def field_table():
    # Local ring R=Z_p[u]/(p^N u, u^v - sum c_i u^i)
    # and integral relations H_{a,b}(S), S^{p^h}-T^{p^h}.
    cnt=0
    for p,N,v in ((3,2,1),(5,2,3),(5,2,4)):
        for c in ({(0,)*(v-1),tuple(p*i for i in range(1,v))}):
            for (a,b),h in product(combinations(range(N+1),2),range(N+1)):
                n=p**h
                width=n*v
                def T(x):
                    top=x[v-1]
                    return [x[0]]+[x[i]+x[i-1]+top*c[i-1] for i in range(1,v)]
                def S(x):
                    w=x[-v:]
                    for _ in range(n):
                        w=T(w)
                    return w+x[:-v]
                cols=[]
                for i in range(width):
                    x=[0]*width
                    x[i]=1
                    if i%v:
                        cols.append([y*p**N for y in x])
                    acc=[0]*width
                    for j in range(p**b):
                        if j%p**a==0:
                            acc=[u+w for u,w in zip(acc,x)]
                        x=S(x)
                    cols.append(acc)
                def pred(d):
                    if h<=a:return p**h*v if d<b-a else 0
                    if h>=b:return (p**b-p**a)*(v if d<h else 1)
                    return (p**h if d<b-h else p**h-p**a)*(v if d<b else 1)
                assert p_pieces(cols,width,p,4)==tuple(pred(i) for i in range(4))
                cnt+=1
    print(f"Base-change formula verified on {cnt} finite integral presentations (includes formal rings).")
def windows(n):
    return tuple(combinations(range(n+1),2))


def length(C):
    return C[1]-C[0]


def intersect(C,B):
    return max(0,min(C[1],B[1])-max(C[0],B[0]))


def gate(C,B,n,x,t):
    # All geometric shifts multiplied by two for exact comparisons.
    a,b=max(2*B[0],x),min(2*B[1],2*n-x)
    if b-a<=t:return True
    return b-a<=2*length(C)+t and b<=2*C[1]+x+t and a>=2*C[0]-x-t


def live(C,n,x,t):
    return min(2*C[1],2*n-x)-max(2*C[0],x)>t


@lru_cache(None)
def half_support(C,n,x,t):
    return frozenset((i,j,z)
        for i in range(2*n+1)
        for j in range(2*n+1)
        for z in range(max(0,min(2*C[1],2*n-j-x)-max(2*C[0],i+x)-t)))


def check_metric():
    cases=0
    for n in range(1,6):
        pairs=windows(n)
        for x,t in product(range(0,7), repeat=2):
            for C in pairs:
                assert bool(half_support(C,n,x,t))==live(C,n,x,t)
                for B in pairs:
                    assert gate(C,B,n,x,t)==(half_support(B,n,x,t)<=half_support(C,n,0,0))
                    cases+=1
    print(f"Clipped-window directed conditions matched {cases} support inclusions on half grids.")
    n=3
    labels=windows(n)
    arrays=[d for i in range(3) for d in combinations_with_replacement(labels,i)]
    cases=0
    for x,t in product(range(0,5),repeat=2):
        @lru_cache(None)
        def match(a,b):
            if not a:return not any(live(y,n,2*x,2*t) for y in b)
            if not live(a[0],n,2*x,2*t) and match(a[1:],b):return True
            return any(gate(a[0],y,n,x,t) and gate(y,a[0],n,x,t)
                       and match(a[1:],b[:j]+b[j+1:]) for j,y in enumerate(b))
        def matrices(a,b):
            # Root maps as tuples of bit rows.
            opts=[]
            for B in b:
                v=[1<<i for i,A in enumerate(a)
                    if live(B,n,x,t) and half_support(B,n,x,t)<=half_support(A,n,0,0)]
                opts.append([sum(r) for k in range(len(v)+1) for r in combinations(v,k)])
            return list(product(*opts))
        def compose_ok(G,F,a):
            for i,y in enumerate(a):
                if not live(y,n,2*x,2*t):continue
                row=0
                for j,f in enumerate(F):
                    if (G[i]>>j)&1:row^=f
                if row!=(1<<i):return False
            return True
        for a,b in combinations_with_replacement(arrays,2):
            ok=any(compose_ok(G,F,a) and compose_ok(F,G,b)
                   for G,F in product(matrices(b,a),matrices(a,b)))
            assert ok==match(a,b)
            cases+=1
    print(f"Exhaustive F2 root-matrix search versus matching: {cases} pairs with shifts.")


def cov(A,n):
    return [None]+[sum(a<j<=b for a,b in A) for j in range(1,n+1)]


def reg(A,p,h,i=0):
    return sum((b-h)*(p**h-p**max(a,i)) for a,b in A if max(a,i)<h<b)


def inertia(A,p,h,i=0):
    return sum(min(p**h,p**b-p**max(a,i)) for a,b in A if b>i)


def rank_rows(A,n,p):
    c=cov(A,n)
    H={(i,h):reg(A,p,h,i) for h in range(n+1) for i in range(h+1)}
    D={(i,h):inertia(A,p,h,i) for h in range(n) for i in range(h)}
    R={(i,i+1):c[i+1] for i in range(n)}
    for h in range(n-1,0,-1):
        D[h,h]=p**h*(c[h+1]+sum(c[a+1]-R[a-1,a+1] for a in range(h+1,n)))
        assert D[h,h]==inertia(A,p,h,h)
        for i in range(h):
            w=(p-1)*p**i
            v=H[i,h]-H[i+1,h]-H[i,h+1]+H[i+1,h+1]
            assert v==w*c[i+1]-D[i,h]+D[i+1,h]
            assert v==w*sum(a<=i and h+1<=b for a,b in A)
            R[i,h+1]=v//w
    m=Counter(A)
    for a,b in windows(n):
        assert m[a,b]==R[a,b]-R.get((a-1,b),0)-R.get((a,b+1),0)+R.get((a-1,b+1),0)
    if any(x>=p for x in m.values()):return
    rem=inertia(A,p,0)
    for k in range(1,n+1):
        v=(p**k-p**(k-1))*rem-inertia(A,p,k)+inertia(A,p,k-1)
        for a in range(k):
            v,d=divmod(v,p)
            assert d==m[a,k]
            rem-=d
        assert v==0
    assert rem==0


def selmer_rows(A,n,p,v):
    # Produce unmarked length histograms as the primary groups would give.
    rows=[]
    for h in range(n):
        Z=Counter()
        for a,b in A:
            if h<=a:Z[b-a]+=p**h*v
            elif b<=h:Z[h]+=(p**b-p**a)*(v-1)
            else:
                Z[b-h]+=p**a*v
                Z[b]+=(p**h-p**a)*(v-1)
        rows.append(Z)
    T=Counter(length(C) for C in A)
    assert rows[0]==Counter({l:v*x for l,x in T.items()})
    m=Counter(A)
    for h in range(1,n):
        x=Counter({j:m[h-1,h-1+j] for j in range(1,n-h+2)})
        K=Counter()
        for a,b in A:
            if a>=h-1:continue
            if b<=h:K[h]+=(p**b-p**a)*(v-1)
            else:
                K[b-h]+=p**a*v
                K[b]+=(p**h-p**a)*(v-1)
        for l in range(1,n+1):
            z=rows[h][l]-K[l]-p**h*v*(T[l]-sum(m[a,a+l] for a in range(h-1)))
            assert z==p**(h-1)*(v*(x[l+1]-p*x[l])+(v-1)*(p-1)*x[l-h+1])


def mixed_queries(n):
    rows=[]
    for cuts in product((False,True),repeat=n-1):
        a=[0]+[i+1 for i,c in enumerate(cuts) if c]+[n]
        rows.append(tuple((sum(t>h for t in a),max(t for t in a if t<=h),
                           min(t for t in a if t>=h)) for h in range(n)))
    @lru_cache(None)
    def optimal(ids):
        if len(ids)<=1:return 0
        cost=n
        for h in range(n):
            parts={}
            for j in ids:
                parts.setdefault(rows[j][h],[]).append(j)
            if len(parts)>1:
                cost=min(cost,1+max(optimal(tuple(J)) for J in parts.values()))
        return cost
    assert optimal(tuple(range(len(rows))))==n//2


def observers():
    cases=0
    for n,p,limit in [(3,3,3),(4,5,2)]:
        for k in product(range(limit),repeat=len(windows(n))):
            A=tuple(c for c,i in zip(windows(n),k) for _ in range(i))
            rank_rows(A,n,p)
            selmer_rows(A,n,p,1 if p==3 else 3)
            cases+=1
    rng=Random(20261229)
    for _ in range(250):
        n=rng.randint(2,8)
        A=tuple(rng.choices(windows(n),k=60))
        rank_rows(A,n,7)
        selmer_rows(A,n,7,rng.choice([1,3,5]))
        cases+=1
    print(f"Rank, inertia, regulator and unmarked-group identities checked on {cases} multisets.")
    for n in range(1,10):mixed_queries(n)
    print("Exact minimax budget of stronger mixed oracle checked through N=9.")


def gap(K,p):
    T=8*(p+1)
    r=(T+p-1)//p
    l=K+r
    n=l+11*K
    ss=[[],[]]
    for h in (0,1):
        for a,x in zip((0,1,K,K+1),(p,-1,-p,1)):
            for b,y in zip((2*K,3*K,4*K,5*K),(1,-1,-1,1)):
                shift=l+h*6*K
                ss[(int(x*y<0)+h)%2].extend([(a+shift,b+shift)]*abs(x*y))
    A,B=ss
    assert len(A)==len(B)==T
    assert cov(A,n)==cov(B,n)
    assert sorted(map(length,A))==sorted(map(length,B))
    for h in range(n+1):
        assert reg(A,p,h)==reg(B,p,h) and inertia(A,p,h)==inertia(B,p,h)
    C=(l,l+2*K)
    assert A.count(C)==p
    assert sum(max(length(C),length(b))-intersect(C,b)<K for b in B)==1
    fillers=[(a,b) for a in range(r) for b in range(a+1,n+1) for _ in range(p)]
    assert all(max(length(C),length(b))-intersect(C,b)>K for b in fillers)
    different=False
    for window in windows(n):
        common=sorted((intersect(window,c) for c in fillers))
        X=sorted(common+[intersect(window,c) for c in A])
        Y=sorted(common+[intersect(window,c) for c in B])
        assert max(abs(x-y) for x,y in zip(X,Y))<=1
        different|=any(x!=y and max(x,y)>=2 for x,y in zip(X,Y))
    assert different
    print(f"Separation p={p}, K={K}, N={n}: scalar identities, Hall obstruction, {len(windows(n))} windows.")


def phase_control():
    # Monic cyclic quotient relations of Proposition 3.2.
    for p in (3,5,7,11):
        n=p**2
        f=n-p
        L=(p-1)**2//2
        a=[0]*n
        b=[0]*n
        for i in range(p):
            a[(i*p-f//2+1)%n]+=1
            a[(i*p-f//2-1)%n]-=1
        for i in range(2*L+1):
            z=(-1)**i*comb(2*L,i)
            b[(i-L+p)%n]+=z
            b[(i-L-p)%n]-=z
        for sign in (1,-1):
            t=[u+sign*v for u,v in zip(a,b)]
            assert all(t[-i]==-t[i] for i in range(n)) and sum(t)==0
            assert [primitive(t,p,h) for h in (1,2)]==[p,f+1]
            assert [sum(t[i::p]) for i in range(p)]==[p*(int(i==1)-int(i==p-1)) for i in range(p)]
            cols=[t[i:]+t[:i] for i in range(n)]
            m=f+2-sign
            assert p_pieces(cols,n,p,1)==(m,)
            assert p_pieces(cols+[[1]*n],n,p,1)==(min(n-1,m),)
    print("Formal norm ambiguity: both relations at p = 3, 5, 7, 11.")


def mobile_bounds():
    # Bottleneck on integer intervals using a direct partial-matching search.
    @lru_cache(None)
    def score(A,B,mode):
        if not A:return max((length(t) for t in B),default=0)
        head,tail=A[0],A[1:]
        best=max(length(head),score(tail,B,mode))
        for j,C in enumerate(B):
            err=(max(length(head),length(C))-intersect(head,C)
                 if mode else max(abs(x-y) for x,y in zip(head,C)))
            best=min(best,max(2*err,score(tail,B[:j]+B[j+1:],mode)))
        return best
    n=5
    rng=Random(130762)
    checks=0
    for _ in range(2000):
        A=tuple(rng.choices(windows(n),k=rng.randrange(1,5)))
        B=tuple(rng.choices(windows(n),k=rng.randrange(1,5)))
        m=max(cov(A,n)[1:]+cov(B,n)[1:])
        d=score(A,B,1)
        b=score(A,B,0)
        f=0
        for I in windows(n):
            X=tuple(sorted((0,intersect(C,I)) for C in A if intersect(C,I)))
            Y=tuple(sorted((0,intersect(C,I)) for C in B if intersect(C,I)))
            f=max(f,score(X,Y,0))
        assert b<=d<=2*b and f<=d<=4*m*f
        checks+=1
    print(f"Endpoint, whole-block and window matching bounds on {checks} random pairs.")


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    arithmetic()
    field_table()
    phase_control()
    check_metric()
    mobile_bounds()
    observers()
    gap(2,3)
    gap(3,5)
    print('PASS. Finite arithmetic, algebra and combinatorics only. No Selmer descent or proof certification.')
