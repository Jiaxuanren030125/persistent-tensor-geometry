"""Finite checks for RESULT.md. Uses Python 3.10+ standard library only.

Part 1 computes all Hom constraints and all invariant cores directly over F_2.
Part 2 recomputes the simultaneous matching tests using exact subset packing.
Part 3 checks the interval deletion example by block Hom calculations.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path
import argparse
import json


def bitindices(n):
    while n:
        r=n&-n
        yield r.bit_length()-1
        n ^= r


def rowbasis(rows):
    b={}
    for u in rows:
        while u:
            i=u.bit_length()-1
            if i in b:
                u^=b[i]
            else:
                b[i]=u
                break
    return b


def nullspace(rows,n):
    b=rowbasis(rows)
    piv=sorted(b)
    out=[]
    for j in range(n):
        if j in b:
            continue
        x=1<<j
        for i in piv:
            if (b[i]&x).bit_count()%2:
                x|=1<<i
        out.append(x)
    return tuple(out)


def eq_subspace(U,V):
    return len(rowbasis((*U,*V)))==len(rowbasis(U))==len(rowbasis(V))


def shifted_hom(X,Y,h,n):
    """Encode each endomorphism by its n row masks, lowest row first."""
    rows=[]
    assert len(X)==len(Y)
    for XX,YY in zip(X,Y):
        for i,P in enumerate(XX):
            if i+h>=len(YY):
                continue
            Q=YY[i+h]
            for u in P:
                for v in nullspace(Q,n):
                    rows.append(sum(u<<(n*j) for j in bitindices(v)))
    return nullspace(rows,n*n)


def core(P,hom,n):
    """Intersect all inverse images, recomputing the annihilator at each step."""
    S=tuple(rowbasis(P).values())
    while S:
        ortho=nullspace(S,n)
        rows=list(ortho)
        for T in hom:
            for u in ortho:
                a=0
                for j in bitindices(u):
                    a ^= (T>>(n*j))&((1<<n)-1)
                if a:
                    rows.append(a)
        Y=nullspace(rows,n)
        if Y==S or len(Y)==len(S):
            return S
        S=Y
    return ()


def core_all(flags,n,h):
    hom=shifted_hom(flags,flags,h,n)
    results={P:core(P,hom,n) for flag in flags for P in flag}
    return len(hom),results


def four():
    """Use time unit 1/3, epsilon=1/3."""
    a,b,w,z=1,2,4,8
    common=[[(a,)]*12,[(b,)]*12]
    common+=[[(x,)]*6+[(x,w)]*6 for x in (z,z+a,z+b)]
    common+=[[(a+w,)]*6]
    X=common+[[(a+b,)]]
    Y=common+[[(w+b,)]]
    table={}
    for h in (0,1,5,6,11,12):
        row=[]
        for label,F in (("X",X),("Y",Y)):
            dim,C=core_all(F,4,h)
            row.append(dict(hom=dim,cores=sum(len(c) for c in C.values())))
            for P,S in C.items():
                wanted=P if h<6 or h<12 and P in ((a,),(b,),(a+b,)) else ()
                assert eq_subspace(S,wanted),(label,h,P,S,wanted)
        table[str(h)]=row
    assert not shifted_hom(Y,X,0,4)
    for A,B in ((X,Y),(Y,X)):
        hom=shifted_hom(A,B,1,4)
        assert eq_subspace(hom,(sum(1<<(5*i) for i in range(4)),))
    return table


def build_graph_case(edges,g,k,side):
    m=len(edges)
    slots=k*m
    r=(g+1)*slots+3*g+2
    Z=tuple(1<<j for j in range(r))
    V=[Z[i*slots:(i+1)*slots] for i in range(g+1)]
    R=Z[(g+1)*slots:(g+1)*slots+g]
    D=Z[-2*(g+1):]
    E,E1=D[:g+1],D[g+1:]
    links={}
    for j,(a,b) in enumerate(edges):
        for x in (a,b):
            links.setdefault(x,[]).append(j)
    lab=[("edge",j) for j in range(m)]+[("pair",j) for j in range(m-1)]+[("bin",)]
    lab.extend(("glue",v,j,l) for v in links for j,l in zip(links[v],links[v][1:]))

    def material(i,t):
        block=V[i]
        items=(i==g if side=="M" else i==0)
        if items:
            def val(v,j):
                return block[2*j+edges[j].index(v)]
            if t[0]=="edge":
                return block[2*t[1]:2*t[1]+2]
            if t[0]=="glue":
                _,v,j,l=t
                return (val(v,j)+val(v,l),)
            return ()
        if t[0]=="edge":
            return block[t[1]::m]
        if t[0]=="pair":
            return tuple(x*3 for x in block[t[1]::m])
        return block

    flags=[]
    W=[]
    for t in lab:
        ws=[material(i,t) for i in range(g+1)]
        flags.append([sum(ws,())+R[:d] for d in range(g)])
        W.append(ws)
    for i in range(g+1):
        for v in (0,)+V[i]:
            for EE in (E,E1):
                flags.append([(v+EE[0],)+EE[1:j+1] for j in range(max(1,i))])
    for aux in R+E+E1:
        flags.append([(aux,)])
        flags.append([(V[1][0]+aux,)])
    return r,flags,W


def test_graph_case(edges,g,k):
    results={}
    for side in ("M","N"):
        n,F,W=build_graph_case(edges,g,k,side)
        total=0
        values=[]
        # All nonterminal intervals are multiples of two in physical time.
        for delay in range(g+1):
            d,C=core_all(F,n,delay)
            values.append(d)
            assert d==1 if delay==0 else d>1
            for i,flag in enumerate(F):
                for P in flag:
                    if not delay:
                        expected=P
                    elif i<len(W):
                        expected=sum(W[i][delay+1:],())
                    else:
                        expected=()
                    assert eq_subspace(C[P],expected),(side,delay,i,P,C[P],expected)
                    total+=1
        results[side]=dict(terminal=n,arms=len(F),hom_dimension=values,
                           core_space_checks=total)
    return results


def interval(n):
    """Compute K via all block morphisms of the interval sums."""
    dead=tuple(2*j for j in range(1,n+1))
    checked=0
    for h in range(2*n+1):
        for p in range(2*n):
            active={j for j in range(n) if dead[j]>p}
            kern={j for j in active if dead[j]<=p+h}
            while True:
                grown=kern|{b for a in kern for b in active if p+h<dead[b]<=dead[a]+h}
                if grown==kern:
                    break
                kern=grown
            if h>=2:
                assert kern==active
            if p==0 and h<2:
                assert not kern
            checked+=1
    return checked


def greedy_chromatic(n,edges):
    """Exact chromatic number by backtracking, not by edge-mask capacities."""
    nbrs=[set() for _ in range(n)]
    for i,j in edges:
        nbrs[i].add(j)
        nbrs[j].add(i)
    order=sorted(range(n),key=lambda i:-len(nbrs[i]))
    c=[-1]*n

    def rec(pos,used,best):
        if used>=best or pos>=n:
            return min(used,best)
        v=order[pos]
        forbid={c[j] for j in nbrs[v]}
        for a in range(used+1):
            if a not in forbid:
                c[v]=a
                best=min(best,rec(pos+1,max(a+1,used),best))
                c[v]=-1
        return best
    return rec(0,0,n+1)


def packing(masks):
    """Minimum number of target rank profiles by disjoint subset packing."""
    n=len(masks)
    good={0}
    for A in range(1,1<<n):
        union=0
        for i in bitindices(A):
            if masks[i]&union:
                break
            union|=masks[i]
        else:
            good.add(A)
    @cache
    def dp(S):
        if not S:
            return 0
        i=S&-S
        return min(1+dp(S^A) for A in good if A&i and A&S==A)
    return dp((1<<n)-1)


def enumeration():
    counts=Counter()
    tested=0
    for n in range(2,7):
        all_e=tuple(combinations(range(n),2))
        for mask in range(1,1<<len(all_e)):
            edges=tuple(all_e[j] for j in bitindices(mask))
            bits=[sum(1<<j for j,e in enumerate(edges) if v in e) for v in range(n)]
            if 0 in bits:
                continue
            chi=greedy_chromatic(n,edges)
            loads=packing(bits)
            assert loads==chi
            counts[chi]+=1
            for k,g in ((2,3),(2,4),(3,4)):
                # delta in [0,1) has merged targets. For delta >= 1
                # check both forward and backward allocation conditions.
                possible=[]
                for b in range(1,g):
                    ok=True
                    for j in range(1,g):
                        jp=j+b
                        if jp>=g:
                            continue
                        ok &= (g-1-jp)*k+loads<=(g-j)*k
                        ok &= (g-jp)*k<=(g-1-j)*k
                    if ok:
                        possible.append(b)
                assert min(possible)==min(g-1,max(1,(chi+k-1)//k-1))
                tested+=1
    return dict(graphs=sum(counts.values()),chi={str(k):v for k,v in counts.items()},
                packing_thresholds=tested)


def run():
    return dict(four_dimensional=four(),single_edge=test_graph_case([(0,1)],3,2),
                path=test_graph_case([(0,1),(1,2)],3,2),
                intervals=sum(interval(n) for n in range(3,24)),
                packing=enumeration())


if __name__=='__main__':
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--write',action='store_true')
    ns=args.parse_args()
    out=run()
    data=Path(__file__).with_name('verified.json')
    if ns.write:
        data.write_text(json.dumps(out,indent=2,sort_keys=True)+'\n',encoding='utf8')
    else:
        assert json.loads(data.read_text(encoding='utf8'))==out
    print(json.dumps(out,sort_keys=True))
