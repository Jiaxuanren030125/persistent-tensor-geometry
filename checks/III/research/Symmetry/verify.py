"""Small exact checks for the note. Run with Python 3.10 or newer."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product, permutations
from math import comb, factorial as fac, gcd, lcm, prod


def eye(size=1):
    return {(i,i):1 for i in range(size)}


def compose(g, f):
    m = Counter()
    for (i,j),a in g.items():
        for (h,k),b in f.items():
            if h == j:
                m[i,k] += a*b
    return {k:v for k,v in m.items() if v}


def plus(p, h):
    return (p[0]+h,p[1]+h)


def grid_check(bounds, h, arrow, comparison):
    """Check diamonds, edge naturality, and diagonal returns in two directions."""
    for layer in (0,1):
        for p in product(range(*bounds), repeat=2):
            f = comparison(layer,p)
            ph = plus(p,h)
            assert compose(comparison(1-layer,ph),f) == arrow(layer,p,plus(ph,h))
            for q in ((p[0]+1,p[1]),(p[0],p[1]+1)):
                a = arrow(layer,p,q)
                assert compose(arrow(layer,q,plus(p,1)),a) == arrow(layer,p,plus(p,1))
                assert compose(comparison(layer,q),a) == compose(arrow(1-layer,ph,plus(q,h)),f)


def box_checks():
    def region(layer,p):
        x,y=p
        if layer == 0:
            return 'S' if min(p)>=0 and max(p)<8 else ''
        if min(p)<1 or max(p)>=13:
            return ''
        if max(p)<9:
            return 'W' if min(p)<3 else 'S'
        return ('X' if x>=9 else 'Y') if min(p)<3 else ''
    def arrow(layer,p,q):
        a,b=region(layer,p),region(layer,q)
        if not a or not b:
            return {}
        if a==b:
            return eye(j+1 if a=='W' else 1)
        assert a=='W'
        return {(0,0):1} if b=='X' else {(0,j):1} if b=='Y' else total
    def comparison(layer,p):
        a,b=region(layer,p),region(1-layer,plus(p,h))
        if not a or not b:
            return {}
        if a=='W':
            return total
        if b=='W':
            return {(j//d,0):1}
        return eye()
    for d in (2,3,5):
        J=range(d,3*d)
        assert all((x+y)//d==x//d+y//d for x,y in product(J,repeat=2) if x+y in J)
        for j in (1,*J):
            total={(0,k):1 for k in range(j+1)}
            h=3 if j==1 else 1
            grid_check((-1,14),h,arrow,comparison)
    print('Box comparisons PASS for the base and products d=2,3,5')


def twist_checks():
    def region(p):
        if p==(0,0):
            return 'P'
        if min(p)>=1 and max(p)<=2:
            return 'T'
        x,y=max(p),min(p)
        if 1<=x<=2 and -x<=y<=0:
            return ('R' if x==1 else 'S') if y==-x else 'W'
        return ''
    def arrow(layer,p,q):
        a,b=region(p),region(q)
        if not a or not b or (a,b)==('P','T'):
            return {}
        if a==b:
            return eye(j+1 if a=='W' else 1)
        if b=='T':
            return {(0,j):1} if a=='W' else eye()
        assert b=='W'
        if a=='P':
            return {(0,0):(-1)**(layer*j*(q[0]>q[1]))}
        if a=='R':
            return {(j,0):1}
        return {(k,0):comb(j,k) for k in range(j+1)}
    def comparison(layer,p):
        if h==1:
            return arrow(layer,p,plus(p,h))
        a=region(p)
        if a!='W' or p[0]<p[1] or j%2==0:
            return arrow(layer,p,p)
        return {**eye(j+1),(0,0):-1,(0,1):Q(2,j)}
    for j in range(1,8):
        h=int(j==1)
        grid_check((-3,4),h,arrow,comparison)
    print('Twisted plane PASS at -1, base delay one and powers 2 through 7 at zero')


def barcode_checks():
    """Word positions use the labels from Theorem 7.2 in their printed order."""
    tested = 0
    for k in range(1,5):
        points=[(0,0)]+[(i,0) for i in range(1,k)]
        points += [(0,i) for i in range(1,k) for _ in range(2)]
        a0=len(points)
        points += [(k,0)]*(3*k)+[(0,k)]
        assert len(points)==6*k-1
        def vertex(word):
            return tuple(map(max,zip(*(points[i] for i in word))))
        for j,choices in product(range(2,5),(combinations,combinations_with_replacement)):
            used=set()
            for word in choices(range(len(points)),j):
                if word[0]!=0:
                    continue
                x,y=vertex(word)
                path=[(i,y) for i in range(x,k+1)]+[(k,i) for i in range(y+1,k+1)]
                for u,v in path[1:-1]:
                    out=list(word)
                    if v==y:
                        rep=u if u<k else a0
                    elif x==k:
                        rep=points.index((0,v))
                        if max(out)==a0:
                            out=[c+1 if c==a0 else c for c in out]
                            rep+=1
                    else:
                        out[1]=a0+2+out[1]
                        rep=points.index((0,v))+1
                    reserved=tuple(sorted(c or rep for c in out))
                    assert reserved[0] and reserved not in used
                    assert vertex(reserved)==(u,v)
                    assert choices!=combinations or len(set(reserved))==j
                    used.add(reserved)
                    tested+=1
    print('Barcode reservations PASS for k=1..4, sizes 2..4, total',tested)


def selection_checks():
    """A symmetric tensor is stored by distinct entries in sorted index order."""
    def choose(tensor, death):
        if not tensor:
            return (0,)*len(death)
        def last(word):
            return min(death[u] for u in word)
        w=max(tensor,key=lambda word:(last(word),word))
        pivot=min(w,key=death.__getitem__)
        rest=list(w)
        rest.remove(pivot)
        return tuple(tensor.get(tuple(sorted(rest+[i])),0) if t<=last(w) else 0
                     for i,t in enumerate(death))
    words=list(combinations_with_replacement(range(3),2))
    count=0
    for death in ((1,2,3),(2,1,2),(3,3,3),(3,1,1)):
        for coefficients in product((-1,0,1),repeat=len(words)):
            tensor={w:x for w,x in zip(words,coefficients) if x}
            vector=choose(tensor,death)
            assert any(vector)==bool(tensor)
            for t in (1,2,3):
                projected={w:x for w,x in tensor.items() if min(death[i] for i in w)>t}
                assert choose(projected,death)==tuple(v if d>t else 0 for d,v in zip(death,vector))
                count+=1
        for x in product((-1,0,1),repeat=3):
            tensor={(i,j):x[i]*x[j] for i,j in words if x[i]*x[j]}
            assert choose(tensor,death) in (x,tuple(-c for c in x))
    print('One-parameter line selections PASS for',count,'projections')


def index_checks():
    """GCDs of maximal minors for the path and the triangle in Theorem 8.3."""
    rows=[(10,-6,0),(0,15,-10),(15,0,-6)]
    for l,expected in ((2,10),(3,1)):
        minors=[abs(x[i]*y[j]-x[j]*y[i]) for x,y in combinations(rows[:l],2)
                for i,j in combinations(range(3),2)]
        assert gcd(*minors)==expected
    print('Canonical comparison graph PASS for indices 10 and 1')


def flag_checks():
    def det(rows):
        if not rows:
            return 1
        return sum((-1)**k*v*det([r[:k]+r[k+1:] for r in rows[1:]])
                   for k,v in enumerate(rows[0]) if v)
    for n,levels in ((4,(0,0,0,0,1,1,1)),(5,(1,1,1,1)),(6,(2,0,1,2))):
        values=[]
        for slope in (3,9):
            z=[0,1,2,slope,4,5,6]
            def jet(i,j):
                return [comb(r,j)*z[i]**(r-j) if r>=j else 0 for r in range(n+1)]
            common=[jet(i,j) for i,length in enumerate(levels) for j in range(length)]
            def minor(i,j):
                return det(common+[jet(i,levels[i]),jet(j,levels[j])])
            value=Q(minor(0,2)*minor(1,3),minor(0,3)*minor(1,2))
            assert value==Q(2*(slope-1),slope)
            values.append(value)
        assert values[0]!=values[1]
    print('Flag quotient cross ratios PASS for n=4,5,6')


def orbit_count(xs):
    return fac(len(xs)) // prod(fac(v) for v in Counter(xs).values())


def orbit_size(rows):
    return orbit_count(rows) * prod(fac(sum(row)) // prod(map(fac, row)) for row in rows)


def balanced(a, b, h, w):
    types = [r for r in product(range(w+1), repeat=a) if sum(r) == w]
    return [x for x in combinations_with_replacement(types, h)
            if all(sum(r) == b for r in zip(*x))]


def gram(a, b):
    """Count word intersections and clear the denominators in both forms."""
    rows, cols = balanced(a,b,a,b), balanced(a,b,b,a)
    rw, cw = list(map(orbit_size, rows)), list(map(orbit_size, cols))
    assert sum(rw) == sum(cw) == fac(a*b)//fac(b)**a
    edges = []
    for col in cols:
        states = Counter({((0,)*a,)*a: 1})
        for profile in col:
            words = set(permutations(j for j,m in enumerate(profile) for _ in range(m)))
            counts = Counter()
            for old, n in states.items():
                for word in words:
                    new = tuple(sorted(row[:j]+(row[j]+1,)+row[j+1:]
                                       for row,j in zip(old,word)))
                    counts[new] += n
            states = counts
        edges.append([states[row]*orbit_count(col) for row in rows])
    assert list(map(sum,edges)) == cw
    assert list(map(sum,zip(*edges))) == rw
    factor = lcm(*cw)
    e = list(zip(*edges))
    m = [[sum(x*y*(factor//z) for x,y,z in zip(u,v,cw)) for v in e] for u in e]
    return m, [factor*r for r in rw], rows, len(cols)


def psd_nullity(a):
    """Check PSD by exact symmetric elimination on the upper triangle."""
    previous, nullity = 1, 0
    for i,row in enumerate(a):
        pivot = row[i]
        assert pivot >= 0
        if pivot == 0:
            assert not any(row[i:])
            nullity += 1
            continue
        for j in range(i+1,len(a)):
            for k in range(j,len(a)):
                n = a[j][k]*pivot - row[j]*row[k]
                a[j][k], r = divmod(n, previous)
                assert not r
        previous = pivot
    return nullity


def letter_blocks(rows):
    """Split the balanced space under simultaneous letter permutations."""
    if len(rows[0]) != 3:
        yield [{i:1} for i in range(len(rows))]
        return
    index = {r:i for i,r in enumerate(rows)}
    cycle = [index[tuple(sorted(v[1:]+v[:1] for v in r))] for r in rows]
    swap = [index[tuple(sorted(v[::-1] for v in r))] for r in rows]
    for sign, average in product((-1,1), (True,False)):
        basis = {}
        for i,j in enumerate(cycle):
            u = Counter()
            # (I +/- swap) times the cyclic average or its complement, scaled.
            for k,m in ((i,1 if average else 2),(j,1 if average else -1),
                        (cycle[j],1 if average else -1)):
                u[k] += m
                u[swap[k]] += sign*m
            v = {k:h for k,h in u.items() if h}
            while v and (k:=min(v)) in basis:
                z = basis[k]
                v = {l:z[k]*v.get(l,0)-v[k]*z.get(l,0) for l in v.keys()|z.keys()}
                v = {l:h for l,h in v.items() if h}
            if v:
                basis[min(v)] = v
        yield list(basis.values())


def certificate(a,b,value):
    m,w,rows,c = gram(a,b)
    diff = [[x*value.denominator - (i==j)*w[i]*value.numerator
             for j,x in enumerate(row)] for i,row in enumerate(m)]
    blocks = list(letter_blocks(rows))
    assert sum(map(len,blocks)) == len(rows)
    nullity = 0
    for k,block in enumerate(blocks):
        def entry(u,v):
            return sum(x*y*diff[i][j] for i,x in u.items() for j,y in v.items())
        assert all(not sum(x*v.get(i,0) for i,x in u.items())
                   for old in blocks[:k] for u in old for v in block)
        assert all(not entry(u,v) for old in blocks[:k] for u in old for v in block)
        nullity += psd_nullity([[entry(u,v) for v in block] for u in block])
    assert nullity == 1
    assert lower_sq(a,b) <= value <= Q(1,fac(a)**(b-1))
    print(f'({a},{b}) rows={len(w)} cols={c} blocks={list(map(len,blocks))} '
          f'bound={lower_sq(a,b)} squared minimum={value} nullity=1', flush=True)


def lower_sq(a,b):
    if a == 1:
        return Q(1)
    r,m = a-1,b-a+1
    assert b >= r*r
    transfer = Q(fac(b)//fac(b-r*r), comb(b,r)**r * fac(r*r))
    return (lower_sq(r,m) * Q(a,comb(a*r,r))**2 * transfer
            / (a**m * comb(b,r)))


def spectral_checks():
    for a,b,den in ((2,2,4),(3,4,1296),(3,6,87480)):
        certificate(a,b,Q(1,den))
    certificate(3,7,Q(19,5715360))
    certificate(3,8,Q(1,2177280))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    box_checks()
    twist_checks()
    selection_checks()
    barcode_checks()
    index_checks()
    flag_checks()
    spectral_checks()
