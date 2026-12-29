"""Direct F2 calculation on the two 25-point flag filtrations in section 8."""
from tiny import table,R
from itertools import combinations,combinations_with_replacement
from collections import Counter
import json

def reduce_vec(Y,x):
    while x:
        i=x.bit_length()-1
        if i not in Y:break
        x^=Y[i]
    return x
def reduce_all(Y,x):
    for i in sorted(Y,reverse=True):
        if (x>>i)&1:x^=Y[i]
    return x
def span(V):
    Y={}
    for x in V:
        z=reduce_vec(Y,x)
        if z:Y[z.bit_length()-1]=z
    return Y
def kernel(n,eq):
    P=span(eq);res=[]
    for i in range(n):
        if i in P:continue
        v=1<<i
        for j in sorted(P):
            if (v&P[j]).bit_count()%2:v|=1<<j
        assert all(not (v&w).bit_count()%2 for w in eq)
        res.append(v)
    return res

def filtered(M):
    def birth(s):return max((M[i][j]-R for i,j in combinations(s,2)),default=-R)
    S=sorted((s for r in (1,2,3,4) for s in combinations(range(25),r) if birth(s)<=136),
              key=lambda s:(birth(s),len(s),s))
    assert all(birth(s)>136 for s in combinations(range(25),5))
    ind={s:i for i,s in enumerate(S)}
    H={};new=set();bars=[]
    for i,s in enumerate(S):
        v=sum(1<<ind[f] for f in combinations(s,len(s)-1)) if len(s)>1 else 0
        w=reduce_vec(H,v)
        if not w:
            new.add(i);continue
        j=w.bit_length()-1
        new.remove(j);H[j]=w
        if birth(s)>birth(S[j]):bars.append((len(s)-2,birth(S[j]),birth(s)))
    assert len(new)==1 and len(S[next(iter(new))])==1
    allE=[s for s in S if len(s)==2]
    ie={e:i for i,e in enumerate(allE)}
    allT=[s for s in S if len(s)==3]
    it={t:i for i,t in enumerate(allT)}
    B={};mod={};ts={}
    for t in range(100,137):
        E=[e for e in allE if birth(e)<=t]
        T=[f for f in allT if birth(f)<=t];ts[t]=T
        equations=[sum(1<<ie[g] for g in combinations(f,2)) for f in T]
        Z=kernel(len(E),equations)
        exact=span(sum(1<<ie[e] for e in E if i in e) for i in range(25))
        basis=[]
        for v in Z:
            z=reduce_vec(exact,v)
            if z:basis.append(z);exact[z.bit_length()-1]=z
        B[t]=basis
        mod[t]=span(sum(1<<it[f] for f in T if e[0] in f and e[1] in f) for e in E)
    cache={}
    def cup(c,u,v):
        if (c,u,v) not in cache:
            x=sum(1<<it[(i,j,k)] for i,j,k in ts[c] if (u>>ie[i,j])&1 and (v>>ie[j,k])&1)
            cache[c,u,v]=reduce_all(mod[c],x)
        return cache[c,u,v]
    def ranks(c,a,b):
        cols=[cup(c,u,v) for u in B[a] for v in B[b]]
        r=len(allT)
        m1=len(span(sum(cup(c,u,v)<<(r*j) for j,v in enumerate(B[b])) for u in B[a]))
        m2=len(span(sum(cup(c,u,v)<<(r*j) for j,u in enumerate(B[a])) for v in B[b]))
        return m1,m2,len(span(cols))
    queries={(c,a,b):ranks(c,a,b) for c,a,b in combinations_with_replacement(range(100,137),3)}
    return sorted(bars),queries
def main():
    b,A=filtered(table(0));c,B=filtered(table(1))
    assert b==c
    assert all(A[z]==B[z] for z in A if z[1]==z[2])
    assert A[100,109,120]==(1,1,1)
    assert B[100,109,120]==(0,0,0)
    assert A[104,109,120]==(1,1,1)
    assert B[104,109,120]==(1,2,2)
    return dict(points=25,offdiag_positive_bars_by_degree=dict(Counter(i for i,a,b in c)),
                equal_input_windows=sum(z[1]==z[2] for z in A),all_sorted_windows=len(A),
                differing_rank_triples=sum(A[z]!=B[z] for z in A),
                probes=[(z,A[z],B[z]) for z in ((100,109,120),(104,109,120))])
if __name__=='__main__':print(json.dumps(main(),indent=2))
