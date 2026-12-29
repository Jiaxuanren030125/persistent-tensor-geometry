"""Finite stress tests of Windows.tex. Run with Python 3.10+ and no packages.

The diagrams in the main test are images of flags modulo flags. They need
not have a common matching of coordinates. Every fibre and linear map is
represented explicitly by its complete finite set of elements or values.
"""
from collections import Counter
from functools import cache
from itertools import product
from random import Random
import json

C = Counter()
rng = Random(3122977)


def up(w, n, change=0):
    x, y, layer = w
    return x+n, y+n, layer ^ change


def before(w, z):
    delta = int(w[2] != z[2])
    return w[0]+delta <= z[0] and w[1]+delta <= z[1]


def linspan(vectors):
    out = {0}
    for v in vectors:
        if v not in out:
            out |= {a^v for a in out}
    return frozenset(out)


def extend(given, domain):
    """Extend a binary linear map on a subspace, by zero on a complement."""
    out = dict(given)
    for a in sorted(domain):
        if a not in out:
            out.update({x^a: y for x,y in out.items()})
    assert out.keys() == domain
    return out


def right_inverse(f):
    """Invert on a complement of the kernel and check all values."""
    q = {0:0}
    for x,y in sorted(f.items(), reverse=True):
        if y not in q:
            q.update({b^y: a^x for b,a in q.items()})
    assert q.keys() == set(f.values())
    assert all(f[y] == x for x,y in q.items())
    return q


def dimension(space):
    n = len(space)
    assert n > 0 and n & (n-1) == 0
    return n.bit_length()-1


def run(gens, deaths, D):
    # At grade w take the image of the active span in V/deaths(w).
    # Use the least unsigned representative of each binary coset.
    @cache
    def data(w):
        A = linspan(v for u,v in gens if before(u,w))
        K = linspan(v for u,v in deaths if before(u,w))
        project = tuple(min(x^k for k in K) for x in range(1<<D))
        space = frozenset(project[x] for x in A)
        assert all(project[x^y] == (project[x]^project[y])
                   for x in range(1<<D) for y in range(1<<D))
        return space,project

    def V(w):
        return data(w)[0]

    @cache
    def T(u,v):
        assert before(u,v)
        target,proj = data(v)
        table = {x:proj[x] for x in V(u)}
        assert set(table.values()) <= target
        return table

    # All grades outside these breakpoints are identified with their floor.
    bounds=[]
    for z in (0,1):
        X = {u[0]+int(u[2]!=z) for u,v in gens+deaths}
        Y = {u[1]+int(u[2]!=z) for u,v in gens+deaths}
        bounds.append(max(dimension(V((x,y,z))) for x,y in product(X,Y)))
    C['pairs'] += 1
    if bounds[1]>bounds[0]:
        C['second_larger'] += 1

    # The algorithmic comparison on all elements of the chosen finite fibres.
    for base in (0,1):
        r=bounds[0]
        A=(base+2*((r+1)//2), base+2*(r//2)+1)
        B=max(A[0]-base,A[1]-base-1)
        E=sum(A)+B
        assert E==2*base+3*r+1+r%2
        @cache
        def win(p):
            assert p[2]==0
            ends=[(up(p,-(j+base),j%2),up(p,j+base,j%2)) for j in range(r+2)]
            im=[set(T(a,b).values()) for a,b in ends]
            assert all(len(b)<=len(a) for a,b in zip(im,im[1:]))
            j=next(j for j in range(r+1) if len(im[j])==len(im[j+1]))
            a,b=ends[j][1],ends[j+1][1]
            f={x:T(a,b)[x] for x in im[j]}
            assert set(f.values())==im[j+1]
            g={x:y for y,x in f.items()}
            idx=[j+(z!=j%2) for z in (0,1)]
            C['image_windows']+=1
            C['inner_N']+=int(j%2)
            return idx,tuple(ends[i] for i in idx),((f,g) if j%2==0 else (g,f))

        def through(w,p,y):
            z=w[2]
            _,ends,G=win(p)
            a,b=ends[z]
            d=ends[1-z][1]
            assert before(w,a) and before(d,y)
            return {x:T(d,y)[G[z][T(w,b)[x]]] for x in V(w)}

        def reconstructed(w):
            z=w[2]
            return through(w,up(w,A[z],z),up(w,E,1))

        for w,t in sample:
            z=w[2]
            p,q=up(w,A[z],z),up(t,A[z],z)
            bridge=up(q,B)
            y=up(t,E,1)
            for u in p,q:
                i,src,G=win(u)
                j,dst,H=win(bridge)
                assert all(before(x,y1) for k in (0,1) for x,y1 in zip(src[k],dst[k]))
                for x in G[z]:
                    u1=T(src[1-z][1],dst[1-z][1])[G[z][x]]
                    u2=H[z][T(src[z][1],dst[z][1])[x]]
                    assert u1==u2
                    C['mixed_inner_elements']+=int(i[0]-i[1]!=j[0]-j[1])
            assert through(w,p,y)==through(w,q,y)==through(w,bridge,y)
            f,g=reconstructed(w),reconstructed(up(w,E,1))
            assert {x:g[f[x]] for x in V(w)}==T(w,up(w,2*E))
            C['algorithmic_returns']+=1
            C['nonzero_algorithmic_returns']+=int(any(g[f[x]] for x in V(w)))

    # Test the different middle-image construction by explicit
    # sections on sources and extensions from target images.
    for one_sided in False,True:
        r=bounds[0] if one_sided else max(1,max(bounds))
        d=2*r+(1 if one_sided else -1)

        @cache
        def tag(w):
            def a(j):
                return up(w,j,j%2)
            if one_sided:
                mid = r+(a(r)[2]!=0)
                I = V(a(mid))
                sset=range(-1,r+1)
                tset=range(r+1,2*r+3)
                full=False
            else:
                mid=r
                Z=T(a(r-1),a(r))
                I=set(Z.values())
                full=dimension(I)==r
                sset=range(-1,r)
                tset=range(r,2*r+1)
            if full:
                Iden={x:x for x in I}
                AA=[Z,Iden]
                BB=[right_inverse(Z),Iden]
                SS=TT=[a(r-1),a(r)]
                C['full_rank_tag']+=1
            else:
                alpha=[T(a(j),a(mid)) for j in sset]
                beta=[{x:T(a(mid),a(j))[x] for x in I} for j in tset]
                im=[set(f.values()) for f in alpha]
                ker=[{x for x,y in g.items() if not y} for g in beta]
                assert all(p<=q for p,q in zip(im,im[1:]))
                assert all(p<=q for p,q in zip(ker,ker[1:]))
                si=rng.choice([j for j in range(len(im)-1) if im[j]==im[j+1]])
                ti=rng.choice([j for j in range(len(ker)-1) if ker[j]==ker[j+1]])
                SS=[a(j) for j in sset[si:si+2]]
                TT=[a(j) for j in tset[ti:ti+2]]
                AA=alpha[si:si+2]
                BB=beta[ti:ti+2]
                C['other_tag']+=1
            assert all(set(f.values())<=set(I) for f in AA)
            assert set(AA[0].values())==set(AA[1].values())
            assert {x for x,y in BB[0].items() if not y}=={x for x,y in BB[1].items() if not y}
            ur={}; us={};s={};t={};aa={};bb={}
            for i in (0,1):
                z=SS[i][2];s[z]=SS[i];aa[z]=AA[i]
                h=right_inverse(AA[1-i])
                us[z]={x:h[y] for x,y in AA[i].items()}
                z=TT[i][2];t[z]=TT[i];bb[z]=BB[i]
                h=right_inverse(BB[i])
                ur[z]=extend({x:BB[1-i][y] for x,y in h.items()},V(TT[i]))
            return a(mid),s,t,aa,bb,us,ur

        def edge(x,y):
            middle,S,_,a,_,Us,_=tag(x)
            Middle,_,Tg,_,b,_,Ut=tag(y)
            mid=T(middle,Middle)
            for z in (0,1):
                P,Q=T(S[z],Tg[z]),T(S[1-z],Tg[1-z])
                for u,v in P.items():
                    assert b[z][mid[a[z][u]]]==v
                    h=Q[Us[z][u]]
                    assert h==Ut[z][v] and Ut[1-z][h]==v
                    C['middle_edge_elements']+=1
                C['reversed_offsets']+=int(x[2]!=y[2] and S[z][0]-x[0]>Tg[z][0]-y[0])

        def result(w):
            z=w[2]
            _,s,t,_,_,Us,Ut=tag(w)
            p=up(w,d,1)
            def calculate(data,maps):
                e,f=data[z],data[1-z]
                return {x:T(f,p)[maps[z][T(w,e)[x]]] for x in V(w)}
            out=calculate(s,Us)
            assert out==calculate(t,Ut)
            return out

        for w,t in sample:
            v=up(w,d,1); q=up(t,d,1)
            edge(w,w);edge(w,t);edge(w,v)
            f,g,ft=result(w),result(v),result(t)
            assert {x:g[f[x]] for x in V(w)}==T(w,up(w,2*d))
            assert all(T(v,q)[f[x]]==ft[T(w,t)[x]] for x in V(w))
            C['coefficient_returns']+=1
            C['nonzero_coefficient_returns']+=int(any(g[f[x]] for x in V(w)))


sample=[]
for x,y,z in product(range(-1,4),range(-1,4),(0,1)):
    w=(x,y,z)
    sample.append((w,(x+rng.randrange(0,4),y+rng.randrange(0,4),z)))
for d in range(1,5):
    run([((-6,-6,0),1<<j) for j in range(d)],[],d)
# One input can be identically zero and the other ephemeral.
run([((-1,-1,1),1),((-1,-1,1),2),((-1,-1,1),4)], [((0,0,0),i) for i in [1,2,4]], 3)
for j in range(64):
    d=rng.randrange(1,5)
    cmds=[((rng.randrange(-3,5),rng.randrange(-3,5),rng.randrange(2)),
           rng.randrange(1,1<<d)) for _ in range(rng.randrange(1,8))]
    rels=[((rng.randrange(0,10),rng.randrange(0,10),rng.randrange(2)),
           rng.randrange(1,1<<d)) for _ in range(rng.randrange(0,5))]
    run(cmds,rels,d)

# A separate finite scalar calculation in GF(4)=GF(2)[u]/(u^2+u+1).
mul=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
def pi(f):
    z=[0,0]
    for i,a in f:
        z[i%2]^=a
    return tuple(z)

def twist(f):
    x,y=pi(f)
    return (mul[x][x],mul[y][y])==(y,x)

def cycle_inverse(f,g,m):
    coeff=[0]*m
    for i,x in f:
        for j,y in g:
            coeff[(i+j)%m]^=mul[x][y]
    return coeff[0]==1 and not any(coeff[1:])

for c in (1,2):
    m=2*(4*c+1)
    supports=[[(i,a) for i,a in zip(range(-c,c+1),vals) if a] for vals in product(range(4),repeat=2*c+1)]
    # Non-split: test masks before convolution.
    masks=[v for v in supports if twist(v)]
    for f,g in product(masks,repeat=2):
        C['unsplit_pairs']+=1
        assert not cycle_inverse(f,g,m)
    # Split: get all inverse pairs over one component by an independent search.
    units=[]
    for f,g in product(supports,repeat=2):
        C['short_pairs_F4']+=1
        if cycle_inverse(f,g,m):
            units.append((f,g))
    assert len(units)==3*(2*c+1)
    good=0
    for (e,ei),(f,fi) in product(units,repeat=2):
        if pi(e)==pi(f)[::-1] and pi(ei)==pi(fi)[::-1]:
            good+=1
    assert good
    C['split_solutions']+=good
print(json.dumps(dict(sorted(C.items())),indent=2))
