"""Independent finite checks for Sections 10-12. No external libraries.

Direct pruning uses all pairwise nonzero rectangle morphisms and bit-parallel
iteration on the input and shifted grid. No conjectural formula is used for
that computation. A separate check enumerates dyadic group reachability.
"""
from pathlib import Path
from bisect import bisect_right
import argparse
import json


def groups(s,n):
    D=4*n*s
    yield D,tuple(range(0,D,s))
    J=1
    while 4*J<=s:
        for k in range((n+2*J-1)//(2*J)+2):
            u=2*k*J*s
            E=u+9*J*s
            starts=set(range(u,E+1,2*J))
            for q in range(1,J):
                x=u-q*s
                z=x+s-2*(J+q)
                assert z>=x
                starts.update(range(x,z,2*J))
                starts.add(z)
            order=tuple(sorted(starts))
            assert len(order)<=5*s+1 and E+s<D and order[-1]==E
            assert all(y-x<=s for x,y in zip(order,order[1:]))
            yield E+s,order
        J*=2


def boxes(s,n,side):
    D=4*n*s
    # x birth, y birth, x death, y death
    main=[(i*s,i*s,D,D) for i in range(n)]
    if side=="M":
        main[0]=(0,n*s,D,D)
    result=[(v,"main",None) for v in main]
    for d,starts in groups(s,n):
        for b in starts:
            result.append(((b,-D-d,d,D),"x",starts))
            result.append(((-D-d,b,D,d),"y",starts))
    return result


def rho(b,h,s):
    if h<2:
        return b
    j=1
    while 4*j<=h:
        j*=2
    q=int(h//2)-j
    return ((b+q*s)//(2*j*s))*2*j*s+9*j*s


def reach(starts,h):
    final=starts[-1]
    out={final:final}
    for a,b in zip(reversed(starts[:-1]),reversed(starts[1:])):
        if b-a>h:
            final=a
        out[a]=final
    return out


def analytic(box,h,s,reach_table):
    (x,y,X,Y),kind,starts=box
    if h>=s:
        return (0,0,0,0)
    if kind=="main":
        return rho(x,h,s),rho(y,h,s),X-h,Y-h
    if kind=="x":
        return reach_table[X][x],y,X-h,Y-h
    return x,reach_table[Y][y],X-h,Y-h


def graph(rectangles,h):
    arcs=[]
    back=[[] for _ in rectangles]
    for i,(x,y,X,Y) in enumerate(rectangles):
        a=x+h
        b=y+h
        c=X+h
        d=Y+h
        row=[j for j,(u,v,U,V) in enumerate(rectangles)
             if u<=a<U<=c and v<=b<V<=d]
        arcs.append(row)
        for j in row:
            back[j].append(i)
    return arcs,back


def full_test(s,side,h,sampled):
    n=s*(s.bit_length()-1)
    D=4*s*n
    data=boxes(s,n,side)
    B=[v for v,_,_ in data]
    edges,back=graph(B,h)
    reach_table={d:reach(st,h) for d,st in groups(s,n)}
    expected=[analytic(z,h,s,reach_table) for z in data]
    future=[tuple(q-h for q in v) for v in B]
    grades=sorted(set(q for r in (B+future+expected) for q in r))
    # In the larger example evaluate all breakpoints along either axis
    # against selected values of the other axis, including corner grades.
    if sampled:
        other=[-2*D,-D,-s,-1,0,s,2*s,n*s,(2*n+1)*s,D-s,D-1,D]
        meshes=[(grades,other),(other,grades)]
    else:
        meshes=[(grades,grades)]
    checks=0
    for gx,gy in meshes:
        lookup={}
        width=len(gx)
        def mask(R):
            x,y,X,Y=R
            if R not in lookup:
                strip=sum(1<<j for j,p in enumerate(gx) if x<=p<X)
                lookup[R]=sum(strip<<(j*width) for j,p in enumerate(gy) if y<=p<Y)
            return lookup[R]
        cur=[mask(v) for v in B]
        nxt=[mask(v) for v in future]
        # Iterate by a queue of newly blocked bit positions. A coordinate
        # that is present in the future but absent now is immediately blocked.
        I=cur[:]
        waiting=[i for i,v in enumerate(nxt) if v&~I[i]]
        queued=set(waiting)
        while waiting:
            j=waiting.pop()
            queued.remove(j)
            allowed=I[j]|~nxt[j]
            for i in back[j]:
                w=I[i]&allowed
                if w!=I[i]:
                    if nxt[i]&(I[i]^w) and i not in queued:
                        waiting.append(i)
                        queued.add(i)
                    I[i]=w
        K=[a&~b for a,b in zip(I,nxt)]
        waiting=[i for i,v in enumerate(K) if v]
        queued=set(waiting)
        while waiting:
            i=waiting.pop()
            queued.remove(i)
            for j in edges[i]:
                w=K[j]|(K[i]&I[j])
                if w!=K[j]:
                    K[j]=w
                    if j not in queued:
                        waiting.append(j)
                        queued.add(j)
        for i,(a,b,target) in enumerate(zip(I,K,expected)):
            diff=(a^b)^mask(target)
            if diff:
                t=(diff&-diff).bit_length()-1
                raise AssertionError((s,side,h,i,B[i],target,gx[t%width],gy[t//width]))
        checks+=len(gx)*len(gy)*len(B)
    return checks,sum(map(len,edges))


def direct_runs():
    out=[]
    for s in (4,8):
        grades=[0,1.5,2,3.5,4,5.5,6,7.5,8,9] if s==8 else [k/2 for k in range(2*s+3)]+[2*s,3*s,20*s]
        for side in ("M","N"):
            res=[full_test(s,side,h,s>=8) for h in grades]
            out.append(dict(step=s,side=side,scales=len(grades),
                            boxes=len(boxes(s,s*(s.bit_length()-1),side)),
                            mode="full" if s==4 else "axis slices",
                            component_point_tests=sum(a for a,b in res),
                            directed_block_tests=sum(b for a,b in res)))
    return out


def check_rungs(s):
    m=s.bit_length()-1
    n=s*m
    D=4*s*n
    # Every group in a fixed scale J is a translate of the first. Build
    # that template by the actual step construction. This avoids repeatedly
    # enumerating millions of identical translated breakpoints.
    tt=[]
    J=1
    deaths={D}
    bars=4*n
    while 4*J<=s:
        starts=set(range(0,9*J*s+1,2*J))
        for q in range(1,J):
            x=-q*s
            z=x+s-2*(J+q)
            starts.update(range(x,z,2*J))
            starts.add(z)
        st=tuple(sorted(starts))
        K=(n+2*J-1)//(2*J)+2
        for k in range(K):
            d=(2*k*J+9*J+1)*s
            assert d<D and d not in deaths and d%s==0
            deaths.add(d)
        bars+=len(st)*K
        tt.append((J,st,K))
        J*=2
    if s<=16:
        assert sum(len(z) for d,z in groups(s,n))==bars
    prev=None
    count=0
    for h in range(0,s,2):
        reached=list(range(0,n*s+1,s))
        for J,st,K in tt:
            R=reach(st,h)
            # Source birth bs reaches a rung c exactly if c<=bs+h.
            # The rightmost reachable such rung has the largest endpoint.
            for z in range(1-J,9*J):
                idx=bisect_right(st,z*s+h)-1
                if idx<0:
                    continue
                gain=R[st[idx]]-z*s
                if gain<=0:
                    continue
                for i in range(z if z>=0 else z+2*J,min(n+1,z+2*J*K),2*J):
                    if i*s+gain>reached[i]:
                        reached[i]=i*s+gain
        for i in range(1,n+1):
            reached[i]=max(reached[i],reached[i-1])
        formula=[rho(i*s,h,s) for i in range(n+1)]
        assert reached==formula,(m,h)
        if prev:
            assert all(a>=b for a,b in zip(reached,prev[1:]))
        prev=reached
        count+=n+1
    # As every death is a multiple of s, maxima occur at a grade
    # js-1. For each translated group count starts up to that grade.
    tally=[min(4*n,idx) for idx in range(4*n+1)]
    for J,st,K in tt:
        for z in range(2-J,9*J+2):
            cnt=bisect_right(st,z*s-1)
            for i in range(z if z>=0 else z+2*J,min(4*n+1,z+2*J*K),2*J):
                tally[i]+=cnt
    peak=max(tally)
    at=(len(tally)-1-tally[::-1].index(peak))*s-1
    upper=n+2*peak
    assert upper<=70*s*m
    assert at>=0
    certified=n+2*peak if at>=n*s else None
    return dict(step=s,n=n,boxes_per_side=n+2*bars,
                group_count_per_axis=len(deaths),birth_tests=count,
                degree_upper_bound=upper,degree_exact_if_certified=certified,
                max_aux_at=at,interleaving=n*s//2,pruning=1,
                violates_twice_max_dimension=n*s//2>2*upper)


def run():
    return dict(reach=[check_rungs(2**j) for j in range(2,10)],direct=direct_runs())


if __name__=="__main__":
    ag=argparse.ArgumentParser(description=__doc__)
    ag.add_argument("--write",action="store_true")
    ns=ag.parse_args()
    out=run()
    path=Path(__file__).with_name("dyadic.json")
    if ns.write:
        path.write_text(json.dumps(out,indent=2,sort_keys=True)+"\n",encoding="utf8")
    else:
        assert json.loads(path.read_text(encoding="utf8"))==out
    print(json.dumps(out,sort_keys=True))
