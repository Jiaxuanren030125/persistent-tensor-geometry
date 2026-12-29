from itertools import product
from math import gcd

def card(rank_rows):
    # Binary rank of a list of bit rows.
    basis = {}
    for v in rank_rows:
        while v:
            k = v.bit_length()
            if k not in basis:
                basis[k] = v
                break
            v ^= basis[k]
    return len(basis)

def check_cuts(m):
    tested = 0
    inputs = list(product(range(m), repeat=2))
    for a,b,c,d in product(range(m), repeat=4):
        rows = [(x,y,(a*x+b*y)%m,(c*x+d*y)%m) for x,y in inputs]
        for mask in range(16):
            S = [i for i in range(4) if mask >> i & 1]
            T = [i for i in range(4) if i not in S]
            F = {}
            for z in rows:
                j = sum(z[i]*m**k for k,i in enumerate(T))
                key = tuple(z[i] for i in S)
                F[key] = F.get(key,0) ^ (1 << j)
            def cross(side):
                return len({tuple(z[i] for i in side if i >= 2)
                            for z in rows if all(z[i]==0 for i in side if i<2)})
            assert card(F.values()) == cross(S)*cross(T)
            tested += 1
    return tested

def verify_sum(d,r,s):
    # A=E12(u) E21(-v) E12(u) J.
    u = s*pow(r,-1,d) % d
    v = pow(u,-1,d)
    A,B,C,D = 2*u-u*u*v,u*v-1,1-u*v,v
    assert A*D-B*C==1 and (s-r*A)%d==0 and (-r*C)%d==0
    z,w = (s-r*A)//d, (-r*C)//d
    assert (r*A+d*z,r*C+d*w,d)==(s,0,d)

def score(x,y):
    # Brute witness value formula (12) for integer vectors of length 3.
    if gcd(*x)!=1 or gcd(*y)!=1:
        return None
    d = gcd(*(x[i]*y[j]-x[j]*y[i] for i,j in [(0,1),(0,2),(1,2)]))
    if not d:
        return None
    r = next(t for t in range(d) if all((b-t*a)%d==0 for a,b in zip(x,y)))
    return d*d+min(r,d-r)**2

def rank_three():
    tested=0
    for d in range(1,13):
        for r in range(d):
            if gcd(d,r)!=1:
                continue
            # U=<e1,d e2>, W=<(r,0,d)>. Their mixed wedge divisor is d.
            best=min(v for a in range(-d,d+1) for b in range(-2,3)
                     if (v:=score((a,d*b,0),(r,0,d))) is not None)
            assert best == (d*d+(d>1))
            tested+=1
    return tested

print("cuts",sum(check_cuts(m) for m in (2,3,4)))
tested=0
for d in range(3,51):
    units=[r for r in range(1,d) if gcd(r,d)==1]
    for r,s in product(units,repeat=2):
        verify_sum(d,r,s)
        assert (min(r,d-r)==min(s,d-s)) == ((r-s)%d==0 or (r+s)%d==0)
        tested+=1
print("shared summand",tested)
print("rank three",rank_three())
for m in range(1,11):
    d=2**(m+1)+1
    den=[]
    for r in (1,2):
        # Coordinates of wedge^m_i (r e_i + d f_i) by labelled support.
        v=[r**(m-b.bit_count())*d**b.bit_count() for b in range(2**m)]
        assert gcd(*v)==1 and gcd(*v[1:])==d
        den.append(d*d+min(v[0]%d,(-v[0])%d)**2)
    assert den[0]!=den[1]
print("exterior powers",10)

def det(M):
    # Bareiss elimination over the integers.
    A=[list(row) for row in M]
    n=len(A)
    sign=prev=1
    for k in range(n-1):
        i=next((j for j in range(k,n) if A[j][k]),None)
        if i is None:
            return 0
        if k!=i:
            A[i],A[k]=A[k],A[i]
            sign=-sign
        pivot=A[k][k]
        for x in range(k+1,n):
            for y in range(k+1,n):
                t=A[x][y]*pivot-A[x][k]*A[k][y]
                assert t%prev==0
                A[x][y]=t//prev
        prev=pivot
    return sign*A[-1][-1]

tested=0
for h in range(3,9):
    for d in range(3,20):
        for r in range(1,d):
            if gcd(d,r)!=1:
                continue
            v=[r]+[1]*(h-2)+[d]
            A=[[int(i==j) for j in range(h-1)]+[v[i]] for i in range(h)]
            assert det(A)==d
            for j in range(h):
                B=[row[:j]+row[j+1:] for row in A]
                assert gcd(*(det(B[:i]+B[i+1:]) for i in range(h)))==1
                tested+=1
print("proper frames",tested)

def verify_chain(d,r,s):
    # Section 5.4. Verify F_s G = C F_r and a noninvertible comparison.
    u=s*pow(r,-1,d)%d
    v=pow(u,-1,d)
    a,b,c,e=2*u-u*u*v,u*v-1,1-u*v,v
    assert c%d==0 and (r*a-s)%d==0
    G=[[a,b,(r*a-s)//d],[c,e,r*c//d],[0,0,1]]
    C=[[a,d*b],[c//d,e]]
    assert det(G)==det(C)==1
    lhs=[[d*x+s*z for x,y,z in zip(*G)],G[1]]
    rhs=[[d*x,y,r*x] for x,y in C]
    assert lhs==rhs
    w=pow(s,-1,d)*r%d
    t=(r-s*w)//d
    assert d*t+s*w==r

tested=0
for d in range(3,51):
    units=[r for r in range(1,d) if gcd(r,d)==1]
    for r,s in product(units,repeat=2):
        verify_chain(d,r,s)
        tested+=1
print("mixed chain",tested)

from itertools import combinations
tested=0
for dim in (1,2,3):
    values=range(-2,3) if dim<3 else range(2)
    for f in range(2,7):
        for ratio in (1,2,3):
            J=[[f*ratio**i*int(i==j) for j in range(dim)] for i in range(dim)]
            for vec in product(values, repeat=dim*dim):
                X=[vec[i*dim:(i+1)*dim] for i in range(dim)]
                minors=[det(rows) for rows in combinations(X+J,dim)]
                if gcd(*minors)==1:
                    assert gcd(*minors[1:])==f
                    assert gcd(f,minors[0])==1
                    tested+=1
print("split chains",tested)
