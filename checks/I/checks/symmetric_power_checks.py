"""Finite tests of the matrix and digit claims in review/SAC-referee.md.
Pure Python >=3.10, no external packages. Print a reproducible JSON report.
"""
from itertools import product, combinations_with_replacement
from math import factorial
from random import Random
from collections import Counter
import json
from functools import lru_cache
from math import comb

seed = 48110521
rng = Random(seed)


def need(b, *witness):
    if not b:
        raise ValueError(witness)


def rank_mod_p(rows, p):
    basis={}
    for row in rows:
        v = list(row)
        for j,x in enumerate(v):
            c=x%p
            if not c:
                continue
            if j not in basis:
                d=pow(c,-1,p)
                basis[j]=[(a*d)%p for a in v]
                break
            v[j:] = [(a-c*b)%p for a,b in zip(v[j:],basis[j][j:])]
    return len(basis)


def poly_divides(f,g,p):
    # Polynomials low to high, g monic.
    f=list(f)
    for i in reversed(range(len(f)-len(g)+1)):
        a=f[i+len(g)-1]
        for j,b in enumerate(g):
            f[i+j]=(f[i+j]-a*b)%p
    return not any(f)


def irreducible(n,p):
    masks=[list(z)+[1] for j in range(1,n//2+1) for z in product(range(p), repeat=j)]
    return [list(z)+[1] for z in product(range(p), repeat=n)
            if not any(poly_divides(list(z)+[1],d,p) for d in masks)]


def companion(f,p):
    n=len(f)-1
    return [[int(i==j+1) if j<n-1 else -f[i]%p for j in range(n)] for i in range(n)]


def four(T):
    n=len(T)
    I=[[int(i==j) for j in range(n)] for i in range(n)]
    Z=[[0]*n for _ in range(n)]
    return [[u+v for u,v in zip(a,b)] for a,b in [(I,Z),(Z,I),(I,I),(I,T)]]


def probe_rank(T,coefs,p):
    return rank_mod_p(([a*x for a in coeff for x in row]
                        for block,C in zip(four(T),coefs) for row in block for coeff in C),p)


def adaptive_bound_checks():
    out=[]
    for p,n in [(2,4),(2,5),(3,3),(5,2)]:
        Ts=[companion(f,p) for f in irreducible(n,p)]
        for i,T in enumerate(Ts):
            for j,S in enumerate(Ts):
                r=probe_rank(T,four(S),p)
                need(r==4*n*n-int(i==j)*n,p,n,i,j,r)
        exception_hist=Counter()
        for h in range(80):
            c=rng.randrange(1,2*n+4)
            rows=[rng.randrange(1,n+3) for _ in range(4)]
            blocks=[[[rng.randrange(p) for i in range(c)] for _ in range(w)] for w in rows]
            d=[probe_rank(T,blocks,p) for T in Ts]
            exc=len(d)-d.count(max(d))
            need(2*n*exc<=c and 4*n*exc<=sum(rows),p,n,d,c,rows)
            exception_hist[exc]+=1
        # A single question identifying a given candidate is already known.
        # Compose multiple independent questions to exercise the bound for >1 exceptions.
        depth=min(3,len(Ts)-1)
        joined=[[] for _ in range(4)]
        for j,T in enumerate(Ts[:depth]):
            for q,A in enumerate(four(T)):
                joined[q].extend([0]*(2*n*j)+r+[0]*(2*n*(depth-j-1)) for r in A)
        profiles=[probe_rank(T,joined,p) for T in Ts]
        need(profiles==[4*n*n*depth-n]*depth+[4*n*n*depth]*(len(Ts)-depth),profiles)
        out.append(dict(p=p,n=n,irreducibles=len(Ts),candidate_pairs=len(Ts)**2,
                        rank_sample_histogram=dict(sorted(exception_hist.items())),
                        joined_exceptions=depth,joined_rank=profiles))
    return out


def kron(A,B):
    return [[x*y for x in a for y in b] for a in A for b in B]


def relation_dim(slopes,r,p):
    # Direct computation. Each row represents a generator of the image.
    rows=[]
    n=len(slopes)
    for tags in zip(*slopes):
        factors=[[int(k==i and a is not None) for k in range(n)]+
                 [int(k==i)*(1 if a is None else a) for k in range(n)] for i,a in enumerate(tags)]
        A=[[1]]
        for _ in range(r):
            A=kron(A,factors)
        rows.extend(A)
    return len(rows)-rank_mod_p(rows,p)


def relation_checks():
    result=[]
    for s in (2,3,4):
        m=s+2
        base=[0,None,1,2]+list(range(4,m))
        alt=[0,None,1,3]+list(range(4,m))
        d=[relation_dim([base,x],s,7) for x in (base,alt)]
        need(d==[2**s,2],m,d)
        for i in range(m):
            for right in (base,alt):
                need(not relation_dim([z[:i]+z[i+1:] for z in (base,right)],s,7),i,s)
        result.append(dict(p=7,m=m,s=s,relation_dims=d,after_one_deletion=0))
    return result


# F_16 = F_2[z]/(z^4+z+1). Independent exact symmetry and restriction checks.
def product16(a,b):
    t=0
    while b:
        if b&1:
            t^=a
        b>>=1
        a<<=1
        if a&16:
            a^=19
    return t


mul=[[product16(x,y) for y in range(16)] for x in range(16)]
inv=[None]+[mul[x].index(1) for x in range(1,16)]
def fpower(x,n):
    s=1
    for _ in range(n):
        s=mul[x][s]
    return s


def low_orbit_equations(xs,ys,r,m,short):
    if short:
        powers=[1<<a for a in range(r.bit_length())]
        decomps=[ps for l in range(1,m-1) for ps in combinations_with_replacement(powers,l)
                 if sum(ps)==r]
    else:
        decomps=[(1,)*r]
    labels={}
    rows=[]
    for ps in decomps:
        words=list(product(range(2),repeat=len(ps)))
        weight={word:sum(p*x for p,x in zip(ps,word)) for word in words}
        for v in words:
            # For all-equal weights, v with the same popcount give duplicate constraints.
            if not short and tuple(sorted(v))!=v:
                continue
            kv=[]
            for u in words:
                counts=[0,0,0,0]
                for a,b,p in zip(u,v,ps):
                    counts[2*a+b]+=p
                N=tuple(counts)
                col=labels.setdefault(N,len(labels))
                kv.append((weight[u],col))
            for i,(x,y) in enumerate(zip(xs,ys)):
                row={}
                for d,j in kv:
                    c=fpower(x,d) if x is not None else int(d==r)
                    row[j]=row.get(j,0)^c
                row[-1-i]=fpower(y,weight[v]) if y is not None else int(weight[v]==r)
                rows.append(row)
    n=len(labels)
    out=[[row.get(j,0) for j in list(range(n))+list(range(-m,0))] for row in rows]
    return out,n,labels


def rref(rows,width):
    rows=[r[:] for r in rows]
    i0=0
    for j in range(width):
        i=next((i for i in range(i0,len(rows)) if rows[i][j]),None)
        if i is None:
            continue
        rows[i0],rows[i]=rows[i],rows[i0]
        scale=mul[inv[rows[i0][j]]]
        rows[i0]=[scale[x] for x in rows[i0]]
        for t,row in enumerate(rows):
            if t!=i0 and row[j]:
                w=mul[row[j]]
                row[:]=[x^w[y] for x,y in zip(row,rows[i0])]
        i0+=1
    return rows[:i0]


def count_consistent(rows,n,m):
    allrows=rref(rows,n+m)
    return [r[n:] for r in allrows if not any(r[:n])]


def matrix_from_orbits(z,labels,r):
    words=list(product(range(2),repeat=r))
    out=[]
    for v in words:
        row=[]
        for u in words:
            a=[0,0,0,0]
            for i,j in zip(u,v):
                a[2*i+j]+=1
            row.append(z[labels[tuple(a)]])
        out.append(row)
    return out


def full_iso(xs,ys,r):
    rows,n,labels=low_orbit_equations(xs,ys,r,len(xs),False)
    R=rref(rows,n+len(xs))
    pivot=[next(j for j,x in enumerate(row) if x) for row in R]
    free=[j for j in range(n+len(xs)) if j not in pivot]
    # Any mandatory zero scalar is already a proof of non-isomorphism.
    if any(j>=n and sum(bool(x) for x in row)==1 for row,j in zip(R,pivot)):
        return False
    # Positive witnesses must be actual invertible full matrices.
    for _ in range(250):
        z=[0]*(n+len(xs))
        for j in free:
            z[j]=rng.randrange(int(j>=n),16)
        for j,row in zip(pivot,R):
            for t in free:
                z[j]^=mul[row[t]][z[t]]
        if any(not x for x in z[n:]):
            continue
        for row in rows:
            c=0
            for u,v in zip(row,z):
                c^=mul[u][v]
            need(not c)
        A=matrix_from_orbits(z,labels,r)
        if len(rref(A,len(A)))==len(A):
            return True
    raise ValueError(("Inconclusive, no invertible witness found",xs,ys,r))


def digit_checks():
    ok=[]
    for r in range(1,9):
        for m in range(3,8):
            for _ in range(4):
                xs=rng.sample([None]+list(range(16)),m)
                ys=rng.sample([None]+list(range(16)),m)
                if _==0:
                    ys=xs
                wide,n,_l=low_orbit_equations(xs,ys,r,m,False)
                short,h,_l=low_orbit_equations(xs,ys,r,m,True)
                A=count_consistent(wide,n,m)
                B=count_consistent(short,h,m)
                need(A==B,r,m,xs,ys,A,B)
                ok.append((r,m,n,h))
    four=[]
    base=next(x for x in range(2,16) if fpower(x,4)==x)
    need(base!=2)
    for r in range(1,7):
        for a,b in [(base,base^1),(base,2),(2,3)]:
            x=[0,None,1,a]
            y=[0,None,1,b]
            slots=[1<<j for j in range(r.bit_length()) if r&(1<<j)]
            if len(slots)==1:
                expected=a==b
            elif len(slots)==2:
                expected=(fpower(a,slots[0])==fpower(a,slots[1]))==(fpower(b,slots[0])==fpower(b,slots[1]))
            else:
                expected=True
            actual=full_iso(x,y,r)
            need(expected==actual,r,a,b,actual)
            four.append(dict(r=r,a=a,b=b,isomorphic=actual))
    return dict(field="F2[z]/(z^4+z+1)",system_pairs=len(ok),r_values=list(range(1,9)),
                arm_counts=list(range(3,8)),four_arm_actual_witness_or_exclusion=four)


def cost_checks():
    @lru_cache(None)
    def parts(n,m):
        if n==0:
            return [()]
        out=[]
        for a in range(1,min(m,n)+1):
            out.extend((a,*tail) for tail in parts(n-a,a))
        return out

    @lru_cache(None)
    def brute(n,t):
        if t==1:
            return comb(n,2)
        return min(sum(i*x for i,x in enumerate(arr))+max(brute(x,t-1) for x in arr)
                   for arr in parts(n,n))

    @lru_cache(None)
    def recurrence(n,t):
        if t==1:
            return comb(n,2)
        costs=[]
        for u in range(1,n+1):
            a,b=divmod(n,u)
            costs.append(u*comb(a,2)+a*b+recurrence(u,t-1))
        return min(costs)

    results=[]
    for n in range(1,17):
        for t in range(1,6):
            need(brute(n,t)==recurrence(n,t),n,t)
        need(recurrence(n,max(1,n-1))==n-1,n)
        results.append([recurrence(n,t) for t in range(1,6)])
    return dict(query_bounds=[1,2,3,4,5],candidate_counts=list(range(1,17)),cost=results)


def power_distortion():
    def aggregated(P,n):
        return sum(c*n**i for i,c in enumerate(P))

    def weighted_birth(M, P):
        # Use support and multiplicity of a max convolution, no prefix formula.
        from collections import Counter
        hist=Counter({(-1,-1):1})
        agg=Counter()
        for j,a in enumerate(P):
            for pt,c in hist.items():
                agg[pt]+=a*c
            if j<len(P)-1:
                out=Counter()
                for (x,y),c in hist.items():
                    for (v,w),d in M.items():
                        out[(max(x,v),max(y,w))]+=c*d
                hist=out
        return agg

    def matched_dist(rowsA,rowsB):
        A=sorted((a,c) for a,c in rowsA if c)
        B=sorted((b,c) for b,c in rowsB if c)
        best=0
        while A and B:
            x,c=A.pop()
            y,d=B.pop()
            best=max(best,abs(x-y))
            if c<d:
                B.append((y,d-c))
            if d<c:
                A.append((x,c-d))
        need(not A and not B)
        return best

    count=0
    for h in range(2,10):
        k=h-1
        D=2*k+1
        cases=[([comb(r,j) for j in range(r+1)],D) for r in range(2,11)]
        cases += [([0,1,1],D+1),([3,7,0,2],D+7),([2,17,0,0,1],D+17)]
        for P,H in cases:
            M={(2*i,0):2 for i in range(1,k+1)}
            N={(2*i-1,0):2 for i in range(1,k+1)}
            M[(0,D)]=H+1
            N[(0,D)]=H
            N[(D,D)]=1
            # The extra point is tested independently by checking mismatch
            # after quotient by the full bottom row at each integer shift.
            for delta in range(D):
                need(sum(c for (x,y),c in N.items() if x<=delta and y>0)<H+1)
            A=weighted_birth(M,P)
            B=weighted_birth(N,P)
            for X in A,B:
                need(sum(X.values())==aggregated(P,D+H))
            ds=[]
            for row in (-1,0,D):
                rx=[(x,c) for (x,y),c in A.items() if y==row]
                ry=[(x,c) for (x,y),c in B.items() if y==row]
                ds.append(matched_dist(rx,ry))
            need(max(ds)==1,ds,h,P)
            count+=1
    return dict(cases=count,h_range=[2,9],powers=[2,10],max_dist=1)


if __name__=='__main__':
    report=dict(seed=seed,linear=adaptive_bound_checks(),relations=relation_checks(),digits=digit_checks(),
                adaptive=cost_checks(),distortion=power_distortion())
    print(json.dumps(report,indent=2))
