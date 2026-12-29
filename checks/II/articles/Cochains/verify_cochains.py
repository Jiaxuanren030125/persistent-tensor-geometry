"""Independent finite audits for Cochains.tex. Standard library Python 3.10+.
Run with python -B verify_cochains.py. All assertions are intentional.
The default run is read-only. --record writes a new audit file.
"""
from collections import Counter
from functools import lru_cache
from itertools import product, combinations
from pathlib import Path
from math import comb, floor
from fractions import Fraction
import json,sys

# Integral graded signs on the unital algebra of endomorphisms of
# e_0 degree 0, e_1 degree 0 --> e_2 degree 1, a complex with H=k.
# The algebra has no scalar augmentation. Use E_00 = 1-E_11-E_22
# to test terms that produce a genuine unit during normalization.
deg = [0,0,1]
LETTERS = tuple(a for a in product(range(3),repeat=2) if a!=(0,0))
UNIT = (9,9)

def letter_degree(a):
    return 0 if a==UNIT else deg[a[0]] - deg[a[1]]

def sign(x): return (-1 if x % 2 else 1)

def add_unit(a,coeff):
    if a==(0,0): return [(UNIT,coeff),((1,1),-coeff),((2,2),-coeff)]
    return [(a,coeff)]

def letter_d(a):
    if a==UNIT: return ()
    i,j=a
    out=[]
    if i==1: out+=add_unit((2,j),1)
    if j==2: out+=add_unit((i,1),-sign(letter_degree(a)))
    return out

def mul_letters(a,b):
    if a==UNIT: return [(b,1)]
    if b==UNIT: return [(a,1)]
    return add_unit((a[0],b[1]),1) if a[1]==b[0] else ()

@lru_cache(None)
def conj_letter(a,r):
    # Ad(1 + r E_01). A signed, nontrivial system of transition maps.
    if a==UNIT: return [(UNIT,1)]
    i,j=a
    left=[(i,1)]+([(0,r)] if i==1 else [])
    right=[(j,1)]+([(1,-r)] if j==0 else [])
    out=Counter()
    for (u,c),(v,d) in product(left,right):
        for w,e in add_unit((u,v),c*d):
            out[w]+=e
    return [(w,e) for w,e in out.items() if e]

@lru_cache(None)
def transport(word,r):
    if r==0:return [(word,1)]
    out=[]
    for combi in product(*(conj_letter(a,r) for a in word)):
        w=[];c=1
        for a,x in combi:w.append(a);c*=x
        if c:out.append((tuple(w),c))
    return out

def normalize(chain,word):
    if UNIT not in word:return ((chain,word),)
    if len(chain)==1 and len(word)==1:return ()
    return None

@lru_cache(None)
def sdeg(word):return sum(letter_degree(a)-1 for a in word)

def gdeg(gen):
    s,w=gen
    return sdeg(w)+2-len(s)

@lru_cache(None)
def gen_d(gen):
    chain,word=gen
    p=len(chain)-1
    ans=Counter()
    def add(ch,w,c):
        m=normalize(ch,w)
        if m is not None:ans[m]+=c
    if p:
        for i in range(p+1):
            ch=chain[:i]+chain[i+1:]
            for w,c in transport(word,(ch[0]-chain[0]) if i==0 else 0):
                add(ch,w,-sign(i)*c)
    for i,a in enumerate(word):
        prefix=sdeg(word[:i])
        for w,c in letter_d(a):
            add(chain,word[:i]+(w,)+word[i+1:],sign(p+prefix)*c)
        if i+1<len(word):
            for w,c in mul_letters(a,word[i+1]):
                add(chain,word[:i]+(w,)+word[i+2:],-sign(p+prefix+letter_degree(a))*c)
    for cut in range(1,len(word)):
        l,r=word[:cut],word[cut:]
        for j in range(p+1):
            first=normalize(chain[:j+1],l)
            if first is None:continue
            s=sign((p-j)*sdeg(l)+sdeg(l)-j+1)
            for z,c in transport(r,chain[j]-chain[0]):
                second=normalize(chain[j:],z)
                if second is not None:ans[first+second]+=s*c
    return [(a,c) for a,c in ans.items() if c]

def audit_resolution():
    chains=[s for n in range(1,4) for s in combinations(range(4),n)
            if all((u&v)==u for u,v in zip(s,s[1:]))]
    num=unit=terms=scalars=0
    for chain in chains:
        for n in range(1,4):
            for word in product((*LETTERS,UNIT),repeat=n):
                g=(chain,word)
                dg=gen_d(g)
                if UNIT in word:
                    assert not dg,(g,dg)
                    unit+=1
                    continue
                num+=1
                d2=Counter()
                for mon,c in dg:
                    terms+=1
                    assert sum(gdeg(a) for a in mon)==gdeg(g)+1
                    if not mon:scalars+=1
                    for j,a in enumerate(mon):
                        prefix=sum(gdeg(h) for h in mon[:j])
                        for term,e in gen_d(a):
                            d2[mon[:j]+term+mon[j+1:]]+=sign(prefix)*c*e
                err=[(w,x) for w,x in d2.items() if x]
                assert not err,(g,err[:2])
    assert scalars>0
    return dict(signed_generators=num,unit_relations=unit,terms=terms,scalar_terms=scalars)

def audit_caps():
    cases=comps=0
    for delta in range(1,10):
        for gap in range(2*delta,5*delta+2):
            for offset in range(-2,3):
                a,b=offset,offset+gap
                def send(l,t):
                    if l==0:return (0,min(b,max(a,t)))
                    if t<a+delta:return (0,a)
                    if t>b-delta:return (0,b)
                    return 1,t
                def le(x,y):
                    return x[1]+delta*(x[0]!=y[0])<=y[1]
                vertices=list(product(range(2),range(a-2*delta,b+2*delta+1)))
                # Only minimal covering comparisons are needed,
                # but check all pairs on each truncated interval.
                images={x:send(*x) for x in vertices}
                for x,y in product(vertices,repeat=2):
                    if le(x,y):
                        assert le(images[x],images[y]),(delta,a,b,x,y)
                        comps+=1
                cases+=1
    return dict(bands=cases,inequalities=comps)

def rank_mod2(vectors):
    piv={}
    for w in vectors:
        while w:
            j=w.bit_length()-1
            if j not in piv:
                piv[j]=w;break
            w^=piv[j]
    return len(piv)

def audit_posets():
    tally=Counter(); intervals=0
    for n in range(1,7):
        pairs=list(combinations(range(n),2))
        for mask in range(1<<len(pairs)):
            rel={e for i,e in enumerate(pairs) if mask>>i&1}
            if any((x,y) in rel and (y,z) in rel and (x,z) not in rel
                   for x,y,z in combinations(range(n),3)):continue
            tops=set()
            for a,b in rel:
                intervals+=1
                verts=[v for v in range(a+1,b) if (a,v) in rel and (v,b) in rel]
                faces=[[()]]
                for d in range(1,len(verts)+1):
                    f=[s for s in combinations(verts,d) if all((x,y) in rel for x,y in zip(s,s[1:]))]
                    if not f:break
                    faces.append(f)
                ranks=[0]
                for prev,cur in zip(faces,faces[1:]):
                    number={f:i for i,f in enumerate(prev)}
                    ranks.append(rank_mod2(sum(1<<number[f[:j]+f[j+1:]] for j in range(len(f))) for f in cur))
                ranks.append(0)
                h=[i+1 for i,f in enumerate(faces) if len(f)-ranks[i]-ranks[i+1]>0]
                if h:tops.add(max(h))
            g=max(tops,default=0)
            assert tops==set(range(1,g+1)),(rel,tops)
            tally[(n,g)]+=1
    return dict(orders=sum(tally.values()),intervals=intervals,distribution={f'{n},{g}':tally[n,g] for n,g in sorted(tally)})

def audit_weights():
    n=0
    for a in range(2,18):
        for b in range(a,45):
            for g in range(12):
                for eps in (1,2):
                    m=max(1,(b+g-eps)//(a-1))
                    first=1+(m+1)*(a-1)-g
                    assert first>=b+2-eps
                    if m>=2:
                        p=max(0,m*(a-1)+eps-b)
                        assert 0<=p<=g and a<=m*(a-1)+eps-p<=b
                    n+=1
    return dict(cutoffs=n)

def audit_width():
    # Propagate all possible diagonal U and V matrices in the
    # one-parameter lower-bound proof over prime fields.
    summary={}
    for p in (2,3,5,7):
        mats=[M for M in product(range(p),repeat=4)
              if (M[0]*M[3]-M[1]*M[2])%p]
        paths={}
        for M in mats:
            a,b,c,d=M
            # B proportional to inverse transpose of A.
            paths[M]={tuple(l*v%p for v in (d,-c,-b,a)) for l in range(1,p)}
        start={M for M in mats if M[2]==0}
        # A*e1 proportional e1, final e2^T B proportional e1^T.
        allowed={M for M in mats if M[3]==0}
        active=start
        for m in range(1,16):
            active=set().union(*(paths[M] for M in active))
            assert not active&allowed
        # At a missing site independently choosing the last component
        # permits swapping the two axes. Check all subsets up to m=7.
        checked=0
        for m in range(2,8):
            for subset in range((1<<(m+2))-1):
                seen=[j for j in range(m+2) if (subset>>j)&1]
                if m+1 in seen:
                    start_last=m+1
                    while start_last-1 in seen:start_last-=1
                else:start_last=m+2
                assert start_last>0
                choices={i:int(i>=start_last) for i in seen if 1<=i<=m}
                for i,j in zip(seen,seen[1:]):
                    if j>i+1:continue
                    if i==0:assert choices[j]==0
                    elif j==m+1:assert choices[i]==1
                    else:assert choices[i]==choices[j]
                checked+=1
        summary[p]=dict(invertible=len(mats),initial=len(start),
                        terminal_solutions=len(active&allowed),
                        proper_subsets=checked)
    return {str(p):v for p,v in summary.items()}

def audit_grid_kan():
    # The full product hull in the strict replacement probe is important.
    # Check the upper- and lower-set argument in two dimensions, and
    # exhibit a failure of the minimum condition without product closure.
    pts=list(product(range(3),repeat=2))
    cases=0;miss=None
    def le(p,q):
        return all(a<=b for a,b in zip(p,q))
    def delta(p,d):
        return (p[0]+d,p[1]+d)
    def principal(h,p):
        ok=[x for x in h if le(p,x)]
        return not ok or any(all(le(x,z) for z in ok) for x in ok)
    for m in range(1,4):
        for S in combinations(pts,m):
            for t in (0,1,2):
                raw={delta(p,z) for p in S for z in (-t,t)}
                hull=set(product({x for x,_ in raw},{y for _,y in raw}))
                for q in product(range(-1,5),repeat=2):
                    assert principal(hull,q)
                    assert principal({(-x,-y) for x,y in hull},q)
                    if miss is None and not principal(raw,q):
                        miss=dict(shape=S,t=t,lower=q)
                    cases+=2
    assert miss is not None
    return dict(checks=cases,raw_counterexample=miss)


def audit_cyclic():
    # All unitriangular Toeplitz holonomies through degree m in small fields.
    # Power is computed by truncated multiplication, not by a Frobenius rule.
    counts={}
    for p,m in ((2,4),(2,8),(3,3),(3,9),(5,5)):
        one=(1,)+(0,)*m
        def mul(a,b):
            return tuple(sum(a[j]*b[i-j] for j in range(i+1))%p for i in range(m+1))
        total=0;allowed=0;at_top=0
        for digits in product(range(p),repeat=m):
            series=(1,)+digits
            val=one
            for _ in range(m):val=mul(val,series)
            assert val[:-1]==one[:-1]
            assert val[-1]==pow(digits[0],m,p)
            total+=1
            if digits[0]:
                allowed+=1
                at_top+=(val==one)
        assert allowed and at_top==0
        counts[f'{p},{m}']=dict(checked=total,nonzero_first=allowed,lift_to_top=at_top)
    return counts

def audit_boundaries():
    # A family of tiny finite templates: sets on the plane. Tests enforce
    # both equations, computed separately from global shifted-lane checks.
    from itertools import combinations
    def le(x,y):
        return x[0]<=y[0] and x[1]<=y[1]
    def shift(x,d):
        return x[0]+d,x[1]+d
    def rank_at(births,p):
        return any(le(x,p) for x in births)
    births=[(v,) for v in product(range(3),repeat=2)]
    births+=[s for s in combinations(list(product(range(3),repeat=2)),2)
             if not le(s[0],s[1]) and not le(s[1],s[0])]
    checks=0
    for x,y in product(births,repeat=2):
        for e in (0,1,2):
            true=all(rank_at(y,shift(a,e)) for a in x) and all(rank_at(x,shift(a,e)) for a in y)
            S=set(x)|{shift(b,e) for b in y}
            # Singletons on occupied upsets admit at most one mapping.
            fg=all(not rank_at(x,a) or rank_at(y,shift(a,e)) for a in S)
            gf=all(not rank_at(y,shift(a,-e)) or rank_at(x,a) for a in S)
            assert true==(fg and gf)
            checks+=1
    return checks


def audit_product_caps():
    # Exhaust all comparable pair samples from selected lattices in dimensions
    # 1 to 4, using ordinary grid coordinates at several separations.
    cases=arrows=switches=cartesian=0
    for dim,knots in ((1,(-1,0,1,2,5)),(2,(0,1,3,5)),(3,(0,1,3)),(4,(0,1))):
        for delta in (1,2,3):
            a,b=knots[0],knots[-1]
            points=(a-3*delta,a-delta,*knots,b+delta,b+3*delta)
            def le(x,y,e=0):
                return all(i+e<=j for i,j in zip(x,y))
            def data(x):
                L=(len(knots)+1)*dim
                state=tuple(0 if v<a else len(knots)+1 if v>b else 1+knots.index(v) for v in x)
                rank=sum(state)
                hat=tuple(a-4*delta-(L-rank)*delta if v<a else b+4*delta+rank*delta if v>b else v for v in x)
                corner=all(v<a or v>b for v in x)
                z=tuple(v-delta for v in hat) if corner else hat
                for i,j,k in zip(x,hat,z):
                    if i<a:assert j+2*delta<a and k<a
                    elif i>b:assert j-delta>b and k>b
                    else:assert i==j==k
                return hat,corner,z
            P=list(product(points,repeat=dim))
            tab={x:data(x) for x in P}
            for x in P:
                xh,xc,xz=tab[x]
                for y in product(*(points[points.index(v):] for v in x)):
                    yh,yc,yz=tab[y];cartesian+=1
                    assert le(xh,yh) and le(xz,yz)
                    if xc!=yc:assert le(xh,yh,delta);switches+=1
                    assert le(xz,yh,delta if yc else 0)
                    if le(x,y,delta):
                        assert le(xh,yh,0 if yc else delta)
                        assert le(xh,yh,0 if xc else delta)
                        arrows+=2
            cases+=1
    return dict(grids=cases,cartesian_comparisons=cartesian,strict_cross_arrows=arrows,forced_lane_switches=switches)


def main():
    data=dict(product_caps=audit_product_caps(),cyclic=audit_cyclic(),upsets=audit_boundaries(),width=audit_width(),grid_kan=audit_grid_kan(),resolution=audit_resolution(),caps=audit_caps(),posets=audit_posets(),weights=audit_weights())
    data=json.loads(json.dumps(data))
    record=Path(__file__).with_name('verified.json')
    if sys.argv[1:]==['--record']:
        record.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n',encoding='utf8')
    else:
        assert len(sys.argv)==1
        assert json.loads(record.read_text('utf8'))==data
    print(json.dumps(data,sort_keys=True))

if __name__=='__main__':main()
