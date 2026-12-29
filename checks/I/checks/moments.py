"""Finite checks of SharedTests.tex. Integer arithmetic only; no estimate of a probability."""
from itertools import product,combinations
from collections import Counter
from pathlib import Path
from fractions import Fraction
import json,sys

def req(test,*data):
    if not test: raise ValueError(*data)
def rank(matrix,p):
    piv={}
    for v in matrix:
        x=list(v)
        for i in range(len(x)):
            if x[i]:
                if i not in piv:
                    piv[i]=[a*pow(x[i],-1,p)%p for a in x];break
                x=[(a-b*x[i])%p for a,b in zip(x,piv[i])]
    return len(piv)

def trace_case(n,p):
    # Compare polynomials in z=p^(-s), including perturbations where a sign changes.
    N=p**(n*n);all_m=[0]*(n+1);tr=[0]*(n+1)
    for vals in product(range(p),repeat=n*n):
        t=rank([vals[i:i+n] for i in range(0,n*n,n)],p)
        all_m[t]+=1
        if sum(vals[::n+1])%p==0:tr[t]+=1
    coeff=[p*x-y for x,y in zip(tr,all_m)]
    expected=[p-1]
    for j in range(n):expected=[a-b*p**j for a,b in zip(expected+[0],[0]+expected)]
    req(coeff==expected and sum(all_m)==N and sum(tr)*p==N,(p,n,coeff,expected))
    return dict(n=n,q=p,full=all_m,zero_trace=tr,change_times_population=coeff)
def subgroups():
    # Every Z/4-submodule of Z/4 x Z/2.
    Y=tuple(product(range(4),range(2)))
    def add(u,v):return ((u[0]+v[0])%4,(u[1]+v[1])%2)
    def twice(H):return frozenset(add(x,x) for x in H)
    subs=[]
    for r in range(1,9):
        for T in combinations(Y,r):
            H=frozenset(T)
            if all(add(x,y) in H for x in H for y in H):subs.append(H)
    def dual(a,x):return (a[0]*x[0]+2*a[1]*x[1])%4
    tests=0;domains=0
    for H in subs[1:]:
        K=twice(H)
        gens=[];seen=K
        for y in sorted(H):
            if y in seen:continue
            gens.append(y);seen=seen|{add(x,y) for x in seen}
        req(seen==H)
        D=[a for a in Y if all(dual(a,x)==0 for x in K)]
        for l in [len(gens),len(gens)+1,len(gens)+2]:
            full=Counter();hyp=Counter()
            for maps in product(D,repeat=l):
                ker=frozenset(u for u in Y if all(dual(a,u)==0 for a in maps))
                full[ker]+=1
                if not sum(dual(a,x) for a,x in zip(maps,gens))%4:hyp[ker]+=1
                domains+=1
            N=sum(full.values());req(N==2*sum(hyp.values()))
            for J in subs:
                F=sum(full[u] for u in full if u>=J)
                G=sum(hyp[u] for u in hyp if u>=J)
                req(F==(G if H<=J else 2*G),H,J,F,G)
                if H<=J:req(F*(len(J)//len(K))**l==N)
                tests+=1
    for T in subs:
        for d in range(6):
            # Count generating tuples by subtracting those in proper subgroups.
            g={}
            for H in subs:
                if not H<=T:continue
                g[H]=len(H)**d-sum(n for A,n in g.items() if A<H)
                exp=len(H)**d
                for j in range((len(H)//len(twice(H))).bit_length()-1):
                    exp*=Fraction(2**d-2**j,2**d)
                req(g[H]==exp)
    return dict(group='Z/4 + Z/2',subgroups=len(subs),sampled_maps=domains,identities=tests)
def graphcode():
    # B_x(y_1,y_2) = (x_1*y_1+x_2*y_2, x_2*y_1+x_1*y_2) over Z/m.
    report=[]
    for m in (2,3,4,6):
        pairs=tuple(product(range(m),repeat=2));vecs=[];checked=0
        for a,b in pairs:
            words=[(i,j,(a*i+b*j)%m,(b*i+a*j)%m,0) for i,j in pairs]
            r=[]
            for bits in range(1,16): # marker alone is complement of bits=15
                rows=sorted({tuple(w[i] for i in range(4) if bits>>i&1) for w in words})
                cols=sorted({tuple(w[i] for i in range(4) if not(bits>>i&1)) for w in words})
                index={y:j for j,y in enumerate(cols)}
                mat=[[0]*len(cols) for _ in rows]
                for w in words:
                    v=tuple(w[i] for i in range(4) if bits>>i&1)
                    u=tuple(w[i] for i in range(4) if not(bits>>i&1))
                    mat[rows.index(v)][index[u]]=1
                # Explicit image via the two crossed submatrices.
                image={tuple(sum(((a,b),(b,a))[i][j]*u[j] for j in range(2)
                                 if ((bits>>(i+2))^(bits>>j))&1)%m for i in range(2)) for u in pairs}
                req(len(image)*len(words)==len(rows)*len(cols))
                for p in (2,3,5):
                    req(rank(mat,p)==len(image));checked+=1
                r.append(len(image))
            req(r[-1]==1)
            vecs.append(tuple(r))
        factors=Counter(vecs)
        # Remove the known weighting for all marked cuts exactly.
        weighted={k:Fraction(val,m*m)*Fraction(1,prodall(k)**2) for k,val in factors.items()}
        req(sum(mass*prodall(key)**2 for key,mass in weighted.items())==1)
        ar1=sum(Fraction(1,t[2]) for t in vecs)/(m*m)
        count=sum(1 for (a,b),(x,y) in product(pairs,repeat=2)
                    if (a*x+b*y)%m==0 and (a*y+b*x)%m==0)
        req(ar1==Fraction(count,m**4))
        report.append(dict(modulus=m,rank_checks=checked,distinct_joint_vectors=len(factors),bias=str(ar1)))
    return report
def prodall(vals):
    x=1
    for v in vals:x*=v
    return x

def square_pair():
    def dot(a,b,alt):return (a[0]*b[1-alt]+a[1]*b[alt])%2
    counts=[]
    for i in (0,1):
        valid=0
        for x,y,r,l in product(product(range(2),repeat=2),product(range(2),repeat=2),range(2),range(2)):
            valid+=int(tuple(r*a for a in x)==tuple(l*b for b in y) and not dot(x,y,i))
        counts.append(valid)
    req(counts==[22,20])
    return [str(Fraction(n,64)) for n in counts]

def run():
    return dict(signed_moment_tests=[trace_case(n,p) for p,n in [(2,2),(2,3),(2,4),(3,2),(3,3),(5,2)]],
                nonsplit=subgroups(),code=graphcode(),square_pair=square_pair())
if __name__=='__main__':
    out=run();f=Path(__file__).with_suffix('.json')
    if '--write' in sys.argv:f.write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    else:req(out==json.loads(f.read_text(encoding='utf8')))
    print(out)
