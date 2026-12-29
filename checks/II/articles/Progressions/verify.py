"""Exact checks for Progressions.tex. Uses only the Python standard library."""
from fractions import Fraction as Q
from itertools import permutations, product, combinations
from math import gcd, isqrt
from random import Random

def trim(p):
    p=list(map(Q,p))
    while p and not p[-1]:
        p.pop()
    return tuple(p)

def mul(p,q):
    if not p or not q:
        return ()
    z=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            z[i+j]+=x*y
    return trim(z)

def add(p,q,k=1):
    n=max(len(p),len(q))
    return trim([(p[i] if i<len(p) else 0)+k*(q[i] if i<len(q) else 0) for i in range(n)])

def divmodp(p,q):
    p,q=trim(p),trim(q)
    assert q
    out=()
    while len(p)>=len(q):
        b=(0,)*(len(p)-len(q))+(p[-1]/q[-1],)
        out=add(out,b)
        p=add(p,mul(b,q),-1)
    return out,p

def monic(p):
    return trim([x/p[-1] for x in p]) if p else ()

def gcdp(p,q):
    while q:
        p,q=q,divmodp(p,q)[1]
    return monic(p)

# All nonidentity transformations preserving the Legendre invariant.
# Each row (A,B,C,D) is (A*z+B)/(C*z+D).
transforms=[(-1,1,0,1),(0,1,1,0),(1,0,1,-1),(0,1,-1,1),(1,-1,1,0)]

def shifted(U,delta):
    a,b,c,d=U
    den=trim((d-delta*c,c))
    return (add((b-delta*a,a),den,delta),den)

def compare(x,y):
    return add(mul(x[0],y[1]),mul(y[0],x[1]),-1)

def collision_checks():
    expected=[(1,),(1,-5,1),(5,-5,1),(4,-6,1),(-1,-4,1)]
    all_g=[(1,0,0,1)]+transforms
    for U,P in zip(transforms,expected):
        x=shifted(U,0)
        g=()
        for step in (1,2,3):
            poly=(Q(1),)
            for V in transforms:
                diff=compare(x,shifted(V,2*step))
                assert diff
                poly=mul(poly,diff)
            g=gcdp(g,poly)
            if step==2:
                assert g==P,(g,P)
            if step==3:
                assert g==(1,),g
        if len(P)==1:
            continue
        # All listed collisions at m=3 have u=5-t.
        assert not divmodp(compare(x,((5,-1),(1,))),P)[1]
        # Compute the three exact pairs in the quotient by P.
        J=[]
        for i in range(3):
            h=mul((-2*i,1),(-2*i-1,1))
            a=add((1,),h)
            n=divmodp(mul(mul(mul(a,a),a),(256,)),P)[1]
            d=divmodp(mul(h,h),P)[1]
            conjugate=(d[0]-P[1]*d[1],-d[1]) if len(d)>1 else d
            norm=divmodp(mul(d,conjugate),P)[1]
            assert len(norm)==1
            J.append(trim(c/norm[0] for c in divmodp(mul(n,conjugate),P)[1]))
        assert J[0]==J[2] and J[0]!=J[1]
        if P==expected[1]:
            assert J[:2]==[(Q(16384,3),),(Q(55296,25),)]
        elif P==expected[2]:
            assert J[:2]==[(Q(16384,5),),(Q(2048),)]
        else:
            n,a=J[0]
            assert 2*n-a*P[1]==10816
            assert n*n-n*a*P[1]+a*a*P[0]==28094464
            n,a=J[1]
            assert 2*n-a*P[1]==Q(22592,5)
        # Which target curve can receive a marked/unmarked match from curve 2?
        compatible=[]
        for j in range(3):
            tval=(add(x[0],x[1],-2*j),x[1])
            for k,V in enumerate(all_g):
                p=shifted(V,2)
                val=(add(p[0],p[1],-2),p[1])
                if not divmodp(compare(tval,val),P)[1]:
                    compatible.append((j+1,k))
        assert compatible==[(2,1)]
    print("Exact polynomial gcds for all five transforms at three/four factors passed.")
    print("All four distinct collision pairs have only the unmarked middle-to-middle match.")

def addfrac(A,B,scale=1):
    return (add(mul(A[0],B[1]),mul(A[1],B[0]),scale),mul(A[1],B[1]))

def mulfrac(A,B):
    return mul(A[0],B[0]),mul(A[1],B[1])

def divfrac(A,B):
    assert B[0]
    return mulfrac(A,(B[1],B[0]))

def powfrac(A,d):
    return A if d==1 else mulfrac(A,powfrac(A,d-1))

def scalarfrac(n):
    return trim([n]),(Q(1),)

def quotient3_formulas():
    # Rational functions of U. Check both the input division polynomial and
    # the quotient branch ratio, by exact polynomial equalities.
    one=scalarfrac(1)
    r=((1,),(1,0,-1))
    lam=((1,2),mul((1,-1),mul((1,1),mul((1,1),(1,1)))))
    mu=(mul((1,2),mul((1,2),(1,2))),mul((1,1),mul((1,-1),mul((1,-1),(1,-1)))))
    F=mulfrac(scalarfrac(3),powfrac(r,4))
    F=addfrac(F,mulfrac(addfrac(one,lam),powfrac(r,3)),-4)
    F=addfrac(F,mulfrac(lam,powfrac(r,2)),6)
    F=addfrac(F,powfrac(lam,2),-1)
    assert not F[0]
    def XX(e,f,g):
        v=divfrac(mulfrac(addfrac(e,f,-1),addfrac(e,g,-1)),addfrac(r,e,-1))
        return addfrac(addfrac(mulfrac(scalarfrac(3),e),v,2),r,-2)
    z=scalarfrac(0)
    xo,x1,xl=XX(z,one,lam),XX(one,z,lam),XX(lam,z,one)
    a,b=addfrac(x1,xo,-1),addfrac(xl,xo,-1)
    assert not compare(a,(mul((1,-1),(1,-1)),mul((1,1),(1,1))))
    assert not compare(b,mulfrac(lam,(mul((1,2),(1,2)),(1,))))
    assert not compare(divfrac(b,a),mu)
    print("Degree-three division and quotient branch formulas passed as identities in Q(U).")

def orbit(v):
    return {v,1-v,1/v,v/(v-1),1/(1-v),(v-1)/v}

def den(v):
    return {w.denominator for w in orbit(v)}

def allowed_pairs(u,v):
    return [(a,b) for a,b in product(orbit(u),orbit(v)) if
            (a-b).denominator==1 and (a-b).numerator%2==0 and a!=b
            and (a.denominator!=1 or (a>=2 and b>=2) or (a<=-1 and b<=-1))]

def degree_checks(bound=120):
    init2=set();init4=set()
    n2=n3=n4=0
    for a in range(1,bound+1):
        for b in range(1,a):
            if gcd(a,b)!=1:
                continue
            if a<=48:
                v=Q(a,b)
                for v in [v,-v]:
                    if v!=0 and v!=1:
                        assert all(w==1-v for w in orbit(v) if w!=v and (v-w).denominator==1
                                   and (v-w).numerator%2==0)
            v,w=Q(a,b)**2,Q(a-b,a+b)**2
            if den(v)&den(w):
                init2.add((a,b))
                assert not allowed_pairs(v,w)
            n2+=1
            if (a-b)%2:
                v,w=Q(a,b)**4,Q(a-b,a+b)**4
                if den(v)&den(w):
                    init4.add((a,b))
                    assert not allowed_pairs(v,w)
                n4+=1
    assert init2=={(2,1),(3,1),(4,1),(5,3)}
    assert init4=={(2,1)}
    for a,b in product(range(-bound,bound+1),range(1,bound+1)):
        if gcd(a,b)!=1 or 0 in (b,a,b+2*a,2*b+a,b+a,b-a):
            continue
        u=Q(a,b)
        v=(1+2*u)/((1-u)*(1+u)**3)
        w=(1+2*u)**3/((1-u)**3*(1+u))
        g=3 if (a-b)%3==0 else 1
        pairs=[(b,(b+2*a)//g),(a,(2*b+a)//g),(b+a,(b-a)//g)]
        assert den(v)=={abs(h**3*l) for h,l in pairs}
        assert den(w)=={abs(h*l**3) for h,l in pairs}
        assert not den(v)&den(w)
        n3+=1
    print(f"Denominator checks over primitive parameters bounded by {bound}: degrees 2/3/4 = {n2}/{n3}/{n4}.")

def condition_counts():
    cm={Q(-1),Q(1,2),Q(2)}
    def J(z):
        return 256*(z*z-z+1)**3/(z*z*(z-1)**2)
    total=0
    for m in range(3,13):
        answers=set()
        for b in range(1,16):
            for a in range(-15, 4*m+16):
                if gcd(a,b)!=1:
                    continue
                t=Q(a,b)
                if t in range(2*m):
                    continue
                vals=[t-2*i for i in range(m)]
                rho=len({J(z) for z in vals if z not in cm})
                proposed=int(t in (-1,2*m))+sum(i+j+Q(1,2)==t for i in range(m) for j in range(i,m))
                assert m-rho==proposed
                if m-rho>=2:
                    answers.add(t)
                total+=1
        assert answers=={q+Q(1,2) for q in range(2,2*m-3)}
    print(f"After the isogeny lemma, rational counts agree for {total} parameter/length choices, m=3..12.")
def period_checks():
    # Common units 1/24 give T_0=52/24,T_1=60/24.
    def nat_basis(A,B,s):
        a,b=A
        c,d=B
        values={t:int(a<=t<b and c<=t+s<d) for t in range(-120,121)}
        ok=any(values.values())
        for t in range(-118,119):
            u=values[t]*int(c<=t+s<d-1)
            v=values[t+1]*int(a<=t<b-1)
            ok&=u==v
        return values if ok else {t:0 for t in values}
    for T in [52,60]:
        M,N=(0,T),(24,T-24)
        for s in range(24,49):
            f,g=nat_basis(M,N,s),nat_basis(N,M,s)
            assert (any(f.values()),any(g.values()))==(s<T-24,s<T-24)
            for t in range(61):
                assert f[t]*g[t+s]==int(t+2*s<T)
                assert g[t]*f[t+s]==0
    print("Projection lifetimes passed on the 1/24 lattice for every tested shift through 2.")

    # x -> x^2 in two slots, on the alpha_0, beta_0 transition.
    # First step has G0 upper triangular with diagonal c, first off-diagonal x,
    # upper corner y. The second step has G1=[[c,y],[0,c]]. Ties included.
    # Enumerate all H0 with (0,2) zero in the relaxed first block.
    for p in (2,3):
        counts={};solutions=set()
        for c in range(1,p):
            ci=pow(c,-1,p)
            for x,y in product(range(p),repeat=2):
                for h in product(range(p),repeat=8):
                    a,b,d,e,f,g,j,k=h
                    H=((a,b,0),(d,e,f),(g,j,k))
                    counts[c,y]=counts.get((c,y),0)+1
                    if any((row[0]*c-int(n==0))%p or
                           (row[0]*x+row[1]*c-int(n==1))%p or
                           (row[0]*y+row[1]*x+row[2]*c-int(n==2))%p
                           for n,row in enumerate(H)):
                        continue
                    assert (y*ci-(x*ci)**2)%p==0
                    solutions.add((c,x,y,H))
        assert all(t==p**9 for t in counts.values())
        assert len(counts)==p*(p-1) and len(solutions)==(p-1)*p
    print("Square map in the short three-parameter layout: relaxed fibres of size p^9 for p=2,3.")

def universal_family():
    n=0
    for p in (5,7,11,13,17,19,23,29,31,37):
        for a,b in product(range(p),repeat=2):
            if a==b==0:
                continue
            alpha,beta=-108*a*b**3,432*a*b**5
            x,y=4*b*b,8*b**3
            assert (y*y-x**3-alpha*x-beta)%p==0
            P=4*alpha**3+27*beta**2
            assert -16*P==64*108**3*a*a*b**9*(a-b)
            if P%p:
                assert (1728*4*alpha**3*pow(P,-1,p)-1728*a*pow(a-b,-1,p))%p==0
            else:
                assert a*b*(a-b)%p==0
            n+=1
    print(f"Universal section, discriminant, invariant: {n} finite specializations.")

def matching_check():
    # Exhaust every pair of injections covering the left/right prefixes
    # through m=5 and every truncation. The union must contain a single
    # matching covering both required prefixes.
    count=0
    for m in range(1,6):
        for a in range(m+1):
            perms=list(permutations(range(m),a))
            for left,right in product(perms,repeat=2):
                H=[set() for _ in range(m)]
                for x,y in enumerate(left): H[x].add(y)
                for y,x in enumerate(right): H[x].add(y)
                def good(i,taken):
                    if i==m:
                        return all(j in taken for j in range(a))
                    return ((i>=a and good(i+1,taken))
                        or any(good(i+1,taken|{j}) for j in H[i]-taken))
                assert good(0,set())
                count+=1
    print(f"Combining one-sided covers: all {count} pairs through five factors passed.")

def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]

def prod(A,B,p):
    out=[]
    for row in A:
        v=[0]*len(B[0])
        for x,b in zip(row,B):
            if x:
                v=[t+x*y for t,y in zip(v,b)]
        out.append([t%p for t in v])
    return out

def lifting_automorphism():
    # Check the single-spare-row implementation, using independent hand assembly
    # of the full 76-dimensional matrices for a three-factor model. The identities
    # apply off the curve as well, hence use arbitrary input coordinate planes.
    p=101
    r=76
    starts=[a for i in range(3) for a in (9+23*i,11+23*i)]
    rng=Random(20261229)
    def diag(t,X,inv=False):
        A=eye(r)
        A[5][6]=-1 if inv else 1
        for i in range(3):
            ix=7+23*i
            x,y=X[2*i:2*i+2]
            L=t-2*i
            u,v=x-L,x-1
            z,w=x*u,y*y
            for j,val in enumerate([L,x,y,u,v,z,w]):
                A[ix+2*j][ix+2*j+1]=(-val if inv else val)%p
            for j,(h,l,o) in enumerate([(x,u,z),(z,v,w),(y,y,w)]):
                base=ix+14+3*j
                A[base][base+1]=(-h if inv else h)%p
                A[base+1][base+2]=(-l if inv else l)%p
                A[base][base+2]=(h*l-o if inv else o)%p
        return [[v%p for v in row] for row in A]
    def scaled_pair(t,X,c):
        return tuple([[a*mul%p for a in row] for row in mat] for mul,mat in
                     [(c,diag(t,X)),(pow(c,-1,p),diag(t,X,True))])
    def read(A,Z):
        return [Z[0][0]*A[a][a+1]%p for a in starts]
    def shear(A,Z,x):
        L,R=eye(r),eye(r)
        for i,v in zip(starts,x):
            L[1][i+1]=v
            R[1][i+1]=-v
        return prod(L,A,p),prod(Z,R,p)
    def act(A,Z,H,invH,t,u):
        A,Z=shear(A,Z,read(A,Z))
        x=[Z[0][0]*A[1][j+1]%p for j in starts]
        P=prod(diag(u,H(x)),diag(t,x,True),p)
        Q=prod(diag(t,x),diag(u,H(x),True),p)
        A,Z=prod(P,A,p),prod(Z,Q,p)
        return shear(A,Z,[-v for v in invH(read(A,Z))])
    def undo(A,Z,H,invH,t,u):
        # Invert each of the three operations, in reverse order, on arbitrary
        # matrices. Rerunning act with swapped models is insufficient off stage.
        A,Z=shear(A,Z,invH(read(A,Z)))
        x=[Z[0][0]*A[1][j+1]%p for j in starts]
        P=prod(diag(u,H(x)),diag(t,x,True),p)
        Q=prod(diag(t,x),diag(u,H(x),True),p)
        A,Z=prod(Q,A,p),prod(Z,P,p)
        return shear(A,Z,[-v for v in read(A,Z)])
    def H(x):
        return [(3*x[(j+2)%6]+7*j)%p for j in range(6)]
    def Hinv(y):
        return [((y[(j-2)%6]-7*((j-2)%6))*pow(3,-1,p))%p for j in range(6)]
    for _ in range(20):
        X=[rng.randrange(p) for j in range(6)]
        c=rng.randrange(1,p)
        pair=scaled_pair(7,X,c)
        assert prod(*pair,p)==eye(r)
        answer=act(*pair,H,Hinv,7,10)
        assert answer==scaled_pair(10,H(X),c)
        assert undo(*answer,H,Hinv,7,10)==pair
    for _ in range(10):
        A,Z=eye(r),eye(r)
        for j in range(230):
            x,y=rng.sample(range(r),2)
            c=rng.randrange(1,p)
            A[x]=[(a+c*b)%p for a,b in zip(A[x],A[y])]
            for row in Z:
                row[y]=(row[y]-c*row[x])%p
        assert prod(A,Z,p)==eye(r)
        R,S=act(A,Z,H,Hinv,7,10)
        assert prod(R,S,p)==eye(r)
        assert undo(R,S,H,Hinv,7,10)==(A,Z)
    print("Single-spare-row extension: 20 off-curve scalar stages and 10 general GL(76) pairs, p=101.")

def independent_tests():
    # Validate every directed subset choice in the box construction.
    total=0
    for n in range(1,11):
        for active in product([False,True],repeat=n):
            shifts=[8 if bit else 10 for bit in active]
            for i in range(n):
                T=[17 if j==i else 21 for j in range(n)]
                assert all(s<t-8 for s,t in zip(shifts,T))==active[i]
                assert all(2*s<t for s,t in zip(shifts,T))==active[i]
                total+=1
    # Every path component left by <=w observed edges sees at most one allocated test.
    choices=0
    for w in range(1,6):
        positions=list(range(0,3*(w+1)+1,w+1))
        for k in range(w+1):
            for edges in combinations(range(positions[-1]),k):
                for a,b in combinations(positions,2):
                    assert any(e not in edges for e in range(a,b))
                choices+=1
    print(f"Vector shift support on {total} block/selection cases, {choices} bounded-width path choices.")

def marked_prime_tests():
    # Exact ratio-conjugates for the marked curve formula, without reading parameters
    # from their registers. Use the unordered nonzero finite branch pair.
    trials=0
    for p in range(5,150):
        if any(p%j==0 for j in range(2,isqrt(p)+1)):
            continue
        for t in range(4,p):
            for i,j in [(x,y) for x in range(2) for y in range(2)]:
                u=pow(t,1-2*i,p)
                v=pow(t-2,1-2*j,p)
                w,z=u+pow(u,-1,p),v+pow(v,-1,p)
                ans=(4+2*z)*pow(4-w+z,-1,p)%p
                assert ans==t
                trials+=1
    print(f"Marked reduction reconstruction in {trials} odd-prime cases including reciprocal ambiguities.")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    period_checks()
    independent_tests()
    marked_prime_tests()
    matching_check()
    lifting_automorphism()
    collision_checks()
    quotient3_formulas()
    degree_checks()
    condition_counts()
    universal_family()
    print("PASS. Exact identities and bounded checks only.")
