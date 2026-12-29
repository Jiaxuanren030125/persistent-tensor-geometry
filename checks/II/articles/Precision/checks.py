"""Self-contained finite checks for the extension in Precision.tex.
Python 3.10+, standard library.  All assertions use integers or rationals.
"""
from fractions import Fraction as F
from math import factorial
from itertools import combinations
from collections import Counter


def det(mat):
    mat = [[F(x) for x in row] for row in mat]
    a = F(1)
    for i in range(len(mat)):
        if not mat[i][i]:
            for j in range(i+1, len(mat)):
                if mat[j][i]:
                    mat[i], mat[j] = mat[j], mat[i]
                    a = -a
                    break
            else:
                return F(0)
        pivot = mat[i][i]
        a *= pivot
        for j in range(i+1, len(mat)):
            scale = mat[j][i]/pivot
            mat[j] = [b-scale*c for b, c in zip(mat[j], mat[i])]
    return a


def pt(t):
    c = (1-t*t)/(1+t*t)
    s = 2*t/(1+t*t)
    v = s*s/50
    return [(0, 0, 0), (2+v, 0, 0), (1+2*v, 1+3*v, 0), (1+5*v, F(3,4)+c/2, s/4)]


def sq(t):
    return [sum((a-b)**2 for a,b in zip(i,j)) for i,j in combinations(pt(t),2)]


def path_check():
    nodes = [F(1)+F(j,100) for j in range(6)]
    units = 10**72
    estimates = []
    from math import isqrt
    for t in nodes:
        row = []
        for q in sq(t):
            a = isqrt(q.numerator*units*units//q.denominator)
            row.append(F(a,units))
            assert a*a<=q*units**2<(a+1)**2 and q<9
        estimates.append(row)
    c = det(estimates)
    # Each of 6! terms changes by at most 6*3^5/units, by telescoping.
    e = F(factorial(6)*6*3**5,units)
    assert abs(c) > e
    print('motion length determinant times 10^40, enclosing integers:',
          (c-e)*10**40//1, (c+e)*10**40//1+1)
    assert -17490565 < (c-e)*10**40 < (c+e)*10**40 < -17490564
    q = sq(F(1))
    assert q[1]>q[2] and q[3]>q[4]


def small_budget():
    for s, b in ((2,2),(2,3),(2,4),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8)):
        j = min(2*s-1,b)
        best, pattern = None, None
        seen = {}
        for n in range(1,b+1):
            for support in range(1,min(n,s)+1):
                for keys in combinations(range(13),support):
                    for sep in combinations(range(1,n),support-1):
                        aux=(0,)+sep+(n,)
                        hist=tuple(zip(keys,[b-a for a,b in zip(aux,aux[1:])]))
                        powers=[sum(m*x**k for x,m in hist) for k in range(j+1)]
                        label=tuple(powers[:-1])
                        if label in seen:
                            for prev,hs in seen[label]:
                                q=F(abs(powers[-1]-prev),factorial(j))
                                assert q>0 and q.denominator==1
                                if best is None or q<best: best,pattern=q,(hs,hist)
                        seen.setdefault(label,[]).append((powers[-1],hist))
        if s==2: assert best=={2:1,3:2,4:1}[b]
        print("power equality on 0..12:", s,b,"min",best,"pattern",pattern)


def exact_budgets():
    from math import prod, lcm
    eligible = []
    total=0
    for D in range(5,12):
        for interior in combinations(range(1,D),4):
            nodes=(0,)+interior+(D,)
            total+=1
            den=[prod(x-y for y in nodes if x!=y) for x in nodes]
            h=lcm(*den)
            if h>2160: continue
            weights=[h//d for d in den]
            assert all(sum(w*x**j for x,w in zip(nodes,weights))==0 for j in range(5))
            assert sum(w*x**5 for x,w in zip(nodes,weights))==h
            budget=sum(max(w,0) for w in weights)
            assert h%120==0
            eligible.append((budget,h//120,nodes))
    scores=[min(q for b,q,_ in eligible if b<=n) for n in range(6,17)]
    assert scores==[18]*4+[2]*6+[1]
    aa=(0,17,17,35)
    bb=(5,5,27,32)
    assert [sum(x**j for x in aa)-sum(x**j for x in bb) for j in range(5)]==[0,0,0,0,24*3600]
    print("six-node denominator search",total,"supports; exact Q budgets 6..16",scores)
    print("four-element repeated ideal pair verified, Q=3600")


def le(x,y):
    return all(a==b or a//2<b//2 for a,b in zip(x,y))


def witness_block(edges):
    """Order-complex chains, F2 Betti numbers, Alexander-Whitney cup table."""
    from itertools import product
    # Six coordinates. Indices start at zero in the program.
    Y=set()
    for i,j in edges:
        for a,b in product(range(4), range(6)):
            u=[0]*6
            u[i]=a
            u[3+j]=b
            Y.add(tuple(u))
    P=[('Y',x) for x in sorted(Y)]
    P.extend(('L',x) for x in sorted({u[:3] for u in Y}))
    P.extend(('R',x) for x in sorted({u[3:] for u in Y}))
    P.extend([('A',()),('B',()),('F',())])
    assert Counter(k for k,v in P)==dict(Y=100,L=10,R=16,A=1,B=1,F=1)
    def less(i,j):
        x,u=P[i]; y,v=P[j]
        if x==y:return le(u,v)
        if y=='F':return True
        if y=='A':return x in ('Y','L')
        if y=='B':return x in ('Y','R')
        if x!='Y':return False
        return le(u[:3] if y=='L' else u[3:],v)
    n=len(P)
    nxt=[[j for j in range(i+1,n) if less(i,j)] for i in range(n)]
    assert all(all(k in nxt[i] for k in nxt[j]) for i in range(n) for j in nxt[i])
    def make(tags):
        indices=[i for i in range(n) if P[i][0] in tags]
        chains=[[(i,) for i in indices]]
        while True:
            more=[v+(j,) for v in chains[-1] for j in nxt[v[-1]] if P[j][0] in tags]
            if not more: break
            chains.append(more)
        return chains
    def f2betti(chains):
        ranks=[0]
        for prev,cur in zip(chains,chains[1:]):
            rows={x:i for i,x in enumerate(prev)}
            piv={}
            for sig in cur:
                v=sum(1<<rows[sig[:i]+sig[i+1:]] for i in range(len(sig)))
                while v:
                    j=v.bit_length()-1
                    if j not in piv:
                        piv[j]=v;break
                    v ^= piv[j]
            ranks.append(len(piv))
        ranks.append(0)
        return [len(c)-ranks[i]-ranks[i+1] for i,c in enumerate(chains)]
    for key,goal in [('Y',[1,3,3,5]),('YL',[1,3]),('YR',[1,0,3]),('YLA',[1]),('YRB',[1])]:
        chains=make(key)
        bs=f2betti(chains)
        assert bs==goal+[0]*(len(bs)-len(goal)),(key,bs)
        print("block",key,"chain counts",list(map(len,chains)),"F2 Betti",bs)
    # The full order complex has the final cone point F.
    assert all(n-1 in nxt[i] for i in range(n-1))
    chains=make('Y')
    def a(sig,i):
        return int(tuple(P[x][1][i] for x in sig)==(0,2))
    def b(sig,j):
        return int(tuple(P[x][1][j+3] for x in sig)==(0,2,4))
    for co,dim in ((a,1),(b,2)):
        for sig in chains[dim+1]:
            for i in range(3):
                assert sum(co(sig[:l]+sig[l+1:],i) for l in range(len(sig)))%2==0
    # Fundamental cycles for each edge product.
    table=[]
    for i,j in sorted(edges):
        product3=[sig for sig in chains[3]
                  if all(not P[x][1][u] for x in sig for u in range(6) if u not in (i,3+j))]
        assert product3
        boundary=Counter(sig[:a]+sig[a+1:] for sig in product3 for a in range(4))
        assert set(boundary.values())=={2}
        pairs=[(k,l) for k,l in product(range(3),repeat=2)
             if sum(a(sig[:2],k)*b(sig[1:],l) for sig in product3)%2]
        assert pairs==[(i,j)]
        table.append(pairs[0])
    print("Alexander-Whitney top products F2", table)


def marks():
    from itertools import permutations
    # Distinct landmarks with repeated heights are deliberate.
    xy=[(0,0),(1,0),(0,2),(2,2),(4,2)]
    n=len(xy)
    d=[[max(abs(a-b) for a,b in zip(x,y)) for y in xy] for x in xy]
    diam=max(map(max,d))
    def cloud(x):
        return [(j,y,(4*j+1)*diam+d[j][y],row*3*diam,int((y==x)^bool(row)))
                for j in range(n) for y in range(n) for row in range(2)]
    obj=list(map(cloud,range(n)))
    def betagoods(T):
        return (Counter((u,v) for j,y,u,v,c in T),Counter((c,u) for j,y,u,v,c in T),
                Counter((c,v) for j,y,u,v,c in T))
    assert all(betagoods(T)==betagoods(obj[0]) for T in obj)
    for x,z in permutations(range(n),2):
        other={(j,y,v):(u,c) for j,y,u,v,c in obj[z]}
        costs=[]
        for j,y,u,v,c in obj[x]:
            y2=({x:z,z:x}).get(y,y)
            nu,nc=other[j,y2,v]
            assert c==nc
            costs.append(abs(u-nu))
        assert max(costs)==d[x][z]
        # A low G at landmark x cannot be matched more cheaply.
        target=(4*x+1)*diam
        assert min(max(abs(u-target),v) for j,y,u,v,c in obj[z] if c)==d[x][z]
    assert F(2*1414-1733-1000,1000)>F(1,16)
    tests=0
    for x,T in enumerate(obj):
        for j in range(n):
            for l in range(2*diam+1):
                val=(4*j+1)*diam+F(l,2)
                selected=[c for k,y,u,v,c in T if u<val and v<2*diam]
                assert sum(selected)-j==int(d[x][j]<F(l,2))
                tests+=1
    print("landmark construction",n,"objects,",256*n*n+1,"labels each,",tests,"prefix checks")


def main():
    if not __debug__:
        raise SystemExit("enable assertions")
    path_check()
    small_budget()
    exact_budgets()
    G=((0,0),(0,1),(1,0),(1,2),(2,0))
    witness_block(G)
    witness_block(tuple((j,i) for i,j in G))
    marks()
    order_four_five_copies()
def order_four_five_copies():
    """Find the minimum fourth-moment difference given vanishing lower moments."""
    from itertools import product,accumulate
    def compositions(n):
        for k in range(1,4):
            for ss in combinations(range(1,n),k-1):
                cuts=(0,)+ss+(n,)
                yield tuple(b-a for a,b in zip(cuts,cuts[1:]))
    def run(m):
        patterns=set()
        for u in compositions(m):
            for v in compositions(m):
                for pos in combinations(range(len(u)+len(v)),len(u)):
                    if pos[0]!=0:continue
                    left,right=iter(u),iter(v)
                    w=tuple(next(left) if j in pos else -next(right) for j in range(len(u)+len(v)))
                    h=tuple(accumulate(w))[:-1]
                    nz=[j for j in h if j]
                    changes=sum(a*b<0 for a,b in zip(nz,nz[1:]))
                    if changes>=3:patterns.add((changes,h))
        good=[]
        for changes,h in sorted(patterns):
            if changes==4:
                assert h==(1,-1,1,-1,1)
                for total in range(6,71,2):
                    for b in range(1,total//2):
                        d=total//2-b
                        for c in range(1,total//2):
                            # Distances measured in quarter-units.
                            delta4=4*c+total
                            if (delta4*delta4-total*total)*4*b*d != total**4: continue
                            # Midpoint of first negative interval is total/2 - 2d Delta / total.
                            numerator=total**2-d*delta4-b*total
                            if numerator%(2*total): continue
                            a=numerator//(2*total)
                            e=total//2-a-c
                            if a<1 or e<1:continue
                            gaps=(a,b,c,d,e)
                            nodes=(0,)+tuple(accumulate(gaps))
                            mm=[sum(f*(x**k-y**k) for x,y,f in zip(nodes,nodes[1:],h)) for k in range(1,5)]
                            assert mm[:3]==[0]*3
                            assert 8*abs(mm[3])==abs(b-d)*delta4*total**2
                            if abs(mm[3])<=86400: good.append((h,gaps,abs(mm[3])))
                continue
            assert changes==3 and h.count(0)<=1
            hz=tuple(j for j in h if j)
            for prefix in product(range(1,23),repeat=len(hz)-1):
                rhs=-sum(a*b for a,b in zip(hz,prefix))
                if rhs%hz[-1]:continue
                tail=rhs//hz[-1]
                if not 1<=tail<=22: continue
                gaps=list(prefix)+[tail]
                if 0 in h:
                    ix=h.index(0)
                    gaps.insert(ix,0)
                    right=sum(a*b for a,b in zip(h[ix+1:],gaps[ix+1:]))
                    assert right!=0
                    nodes=(0,)+tuple(accumulate(gaps))
                    val=sum(f*(x*x-y*y) for x,y,f in zip(nodes,nodes[1:],h))
                    if val%(2*right):continue
                    gap=val//(2*right)
                    if gap<=0:continue
                    gaps[ix]=gap
                nodes=(0,)+tuple(accumulate(gaps))
                mm=sum(f*(x*x-y*y) for x,y,f in zip(nodes,nodes[1:],h))
                if mm:continue
                if sum(f*(x**3-y**3) for x,y,f in zip(nodes,nodes[1:],h)):continue
                a4=abs(sum(f*(x**4-y**4) for x,y,f in zip(nodes,nodes[1:],h)))
                if a4<=86400:good.append((h,tuple(gaps),a4))
        print('4th difference at <=5 copies, residual mass',m,
              'patterns',len(patterns),'solutions',good)
        return good
    ans=run(4)+run(5)
    assert min(a4 for h,gaps,a4 in ans)==86400


if __name__ == "__main__":
    main()
