"""Finite regression checks for the fixed-domain manuscript. Uses the standard library."""
import json
from itertools import combinations

def setup(p):
    A=['a'+str(i) for i in range(p)]
    B=['b'+str(i) for i in range(p)]
    P,Q,R='PQR'
    V=A+B+[P,Q,R]
    L=[A+[P],B+[P],[P,Q,R]]+[[A[i],B[i],Q] for i in range(p)]+[[A[i],B[(i+1)%p],R] for i in range(p)]
    if p==2:
        labels=['dummy',P,Q,R,A[0],A[1],B[0],B[1]]
        orders=[[labels[int(x)] for x in row] for row in ['3215467','5417263','7615324','7436251']]
    else:
        orders=[B+[P,A[0],Q]+A[1:p-2]+[R]+A[p-2:],
                A+[P,R,B[0],Q]+B[1:],
                [Q,A[-1],B[-1],A[-2],B[-2],R,P]+[z for i in reversed(range(p-2)) for z in (A[i],B[i])],
                [A[-1],B[0],R]+B[1:p-2]+[B[-1],A[-2],B[-2]]+A[:p-2]+[Q,P]]
    assert all(set(w)==set(V) and len(w)==len(V) for w in orders)
    Z={v:tuple(w.index(v)+1 for w in orders) for v in V}
    coords={**{A[i]:(i,0,1) for i in range(p)},**{B[i]:(i,1,1) for i in range(p)},P:(1,0,0),Q:(0,1,0),R:(1,1,0)}
    return V,L,Z,coords

def rank3(cols,p):
    (a,b,c),(d,e,f),(g,h,i)=cols
    return (a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))%p!=0

def run(p):
    V,L,Z,coords=setup(p)
    seen=0
    for J in [[v] for v in V]+L+[V]:
        q=tuple(max(Z[v][i] for v in J) for i in range(4))
        assert {v for v in V if all(a<=b for a,b in zip(Z[v],q))}==set(J), (p,J)
        for shift in range(-4,5):
            t=tuple(10*(len(V)+1-j)-5+shift for j in q)
            assert {v for v in V if all(a<10*(len(V)+1-b) for a,b in zip(t,Z[v]))}==set(J)
            seen+=1
    idx={v:i for i,v in enumerate(V)}
    expected={t for row in L for t in combinations(sorted(row,key=idx.get),3)}
    triples=0
    for T in combinations(V,3):
        assert rank3([coords[t] for t in T],p)==(T not in expected),(p,T)
        triples+=1
    return dict(p=p,points=len(V),lines=len(L),shifted=seen,triples=triples)
if __name__=='__main__':
    print(json.dumps([run(p) for p in (2,3,5,7,11,13,17,19,23,29,31,47,59,97)],indent=2))
