"""Finite matrix regressions for Section 9.

Use random two-copy persistence presentations over small fields. Compare
every admissible pair of image/kernel choices. No assumption is made that the
chosen presentation splits into interval summands. The checks work in a
common generator space, with the regional relation span used for equality.
"""
from functools import lru_cache
from itertools import product
from random import Random
import json


rng = Random(57291226)


def sub(x,y,c,p):
    return tuple((a-c*b)%p for a,b in zip(x,y))


def echelon(rows,p):
    """One echelon basis, indexed by pivot number."""
    piv = {}
    for x in rows:
        for i,a in enumerate(x):
            a = x[i]
            if not a:
                continue
            if i in piv:
                x = sub(x,piv[i],a,p)
            else:
                z = pow(a,-1,p)
                piv[i] = tuple(z*c%p for c in x)
                break
    return piv


def span(rows,p):
    e=echelon(rows,p)
    return tuple(e[i] for i in sorted(e))


def reduce_by(x,R,p):
    for v in R:
        pivot = next(i for i,y in enumerate(v) if y)
        x=sub(x,v,x[pivot],p)
    return x


def in_span(x,R,p):
    return not any(reduce_by(x,R,p))


def same_class(x,y,R,p):
    return in_span(sub(x,y,1,p), R, p)


def before(z,w):
    a,b,i=z
    c,d,j=w
    return a+(i!=j)<=c and b+(i!=j)<=d


def make_data(r,one,p):
    m=2*r+1 if one else 2*r-1
    n=r+(r+1 if one else 0)
    B=[]
    for _ in range(r):
        a=rng.randrange(-2,m+2)
        B.append((a,a+rng.randrange(-1,2),rng.randrange(2)))
    # The extras contribute at most to the unbounded side. Each is killed
    # in copy zero at the first grade at which it can appear there.
    for _ in range(n-r):
        a=rng.randrange(-1,2*m+1)
        B.append((a,a,1))
    unit=[tuple(int(i==j) for j in range(n)) for i in range(n)]
    R=[((x+1,y+1,0),unit[i]) for i,(x,y,z) in enumerate(B) if i>=r]
    mixed=0
    for _ in range(rng.randrange(1,3*r+3)):
        a=rng.randrange(-1,2*m+2)
        Q=(a,a+rng.randrange(-2,3),rng.randrange(2))
        v=tuple(rng.randrange(p) if before(x,Q) else 0 for x in B)
        if any(v):
            R.append((Q,v))
            mixed+=sum(1 for x in v if x)!=1
    @lru_cache(None)
    def space(t):
        E=tuple(v for v,u in zip(unit,B) if before(u,t))
        Z=span([v for u,v in R if before(u,t)],p)
        if not one or not t[2]:
            assert len(E)-len(Z)<=r
        return E,Z
    def rank(t,u):
        assert before(t,u)
        E,_=space(t)
        _,R=space(u)
        return len(span(E+R,p))-len(R)
    return m,space,rank,mixed


def point(start,offset,k):
    x,y=offset
    return x+k,y+k,start^(k%2)


def choices(r,one,start,offset,m,rank,source):
    chain=[point(start,offset,i) for i in range(m+1)]
    if one:
        mid=r+int(r%2!=start)
    else:
        mid=r if source else r-1
    t=chain[mid]
    I=[]
    indices=range(mid-r,mid) if source else range(mid,mid+r)
    for i in indices:
        a,b=chain[i:i+2]
        if source:
            ok=rank(a,t)==rank(b,t)
        else:
            ok=rank(t,a)==rank(t,b)
        if ok:
            I.append((t,a,b,{a[2]:a,b[2]:b},i))
    if not I:
        x=chain[0] if source else chain[-1]
        assert (rank(x,t) if source else rank(t,x))==0
        I.append((t,None,None,{x[2]:x,1-x[2]:None},None))
    return I


def run():
    seen=skipped=overlap=tests=mixed=zero=0
    for p,r,one in product((2,3,5),range(1,7),(False,True)):
        for _ in range(18):
            m,space,rank,bad=make_data(r,one,p)
            mixed+=bad
            for start in [0,1]:
                sources=choices(r,one,start,(0,0),m,rank,True)
                for orient,offset in ((start,(0,0)),(start,(1,0)),(start,(2,1)),
                                      (start,(0,2)),(1-start,(m,m))):
                    targets=choices(r,one,orient,offset,m,rank,False)
                    for src,dst in product(sources,targets):
                        c,i0,i1,S,i=src
                        b,j0,j1,T,j=dst
                        tests+=1
                        if i is None or j is None:
                            skipped+=1
                        if not one and i==j==r-1 and offset==(0,0):
                            overlap+=1
                        ranks=[]
                        for side in [0,1]:
                            u,v=S[side],T[side]
                            if u is None or v is None:
                                ranks.append(0)
                                continue
                            assert before(u,v)
                            ranks.append(rank(u,v))
                            if i is None or j is None:
                                assert ranks[-1]==0
                                continue
                            assert before(i0,b)
                            Ec,Rc=space(c)
                            Ei,_=space(i0)
                            _,Rt=space(v)
                            # Lift each actual source column into the earlier
                            # one, and verify equality at the actual target.
                            # Rc is an elimination basis for the relations at c.
                            columns=[reduce_by(y,Rc,p) for y in Ei]
                            graph=span([tuple(a)+tuple(y) for a,y in zip(columns,Ei)],p)
                            for x in space(u)[0]:
                                val=reduce_by(x,Rc,p)
                                n=len(x)
                                temp=reduce_by(val+(0,)*n,graph,p)
                                assert not any(temp[:n])
                                y=tuple(-c0%p for c0 in temp[n:])
                                assert same_class(x,y,Rc,p)
                                assert same_class(x,y,Rt,p)
                                seen+=1
                            # A different choice of lift in the earlier source
                            # gives a difference contained in the target kernel.
                            for row in graph:
                                if not any(row[:len(row)//2]):
                                    assert in_span(row[len(row)//2:],Rt,p)
                        assert ranks[0]==ranks[1]
                        zero+=int(ranks[0]==0)
    assert overlap>0 and skipped>0 and seen>0
    return dict(edge_choices=tests, mixed_relations=mixed, skipped_cases=skipped,
                adjacent_overlap=overlap, lifted_columns=seen, zero_edges=zero)


if __name__=="__main__":
    print(json.dumps(run(),sort_keys=True,indent=2))
