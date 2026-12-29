"""Enumerate flag projective planes, rooted at an ordered triangle with a minimum-degree first vertex."""
from collections import Counter
from fractions import Fraction


def bits(s):
    while s:
        v = s & -s
        yield v.bit_length()-1
        s -= v


def projective(n, low):
    vertices = (1 << n)-1
    # A = known adjacency, B = forbidden adjacency, U = completed vertices.
    # Discovered labels are 0,...,k-1. Rooted flag determines 0 and the
    # oriented cycle 1,...,low around it. Unknown labels are interchangeable.
    hist = Counter()
    all_classes = Counter()

    def finish(A, B, U, k, center, rim):
        A, B = A[:], B[:]
        mask = sum(1<<x for x in rim)
        me = 1<<center
        assert A[center] & ~mask == 0 and not B[center] & mask
        A[center] = mask
        B[center] = vertices ^ mask
        for v in bits(vertices ^ mask):
            B[v] |= me
        for i,v in enumerate(rim):
            near = (1<<rim[i-1]) | (1<<rim[(i+1)%len(rim)])
            A[v] |= near | me
            B[v] |= mask ^ near
            if A[v] & B[v]:
                return
        U |= me
        fixed = sum(A[v].bit_count() for v in bits(U))
        if fixed + (n-U.bit_count())*low > 6*(n-1):
            return
        if U == vertices:
            if fixed == 6*(n-1):
                assert validate(A, low)
                hist[sum(mask.bit_count()==low for mask in A)] += 1
                if n<=12:
                    all_classes[canonical(A,low)] += 1
            return
        if k<=U.bit_count():
            return
        high = n-1
        possible = 0
        required = 0
        for v in range(n):
            vmax = min(high, n-B[v].bit_count())
            vmin = max(low, A[v].bit_count())
            if vmax<vmin: return
            possible += vmax
            required += vmin
        if required > 6*(n-1) or possible < 6*(n-1):
            return
        for v in rim:
            for w in bits(A[v]):
                if (A[v] & A[w]).bit_count()>2:
                    return
        # Every discovered, unfinished vertex has a finished neighbor u.
        # The link of u forces two consecutive edges a-u-b in the link of w.
        w = max(bits((1<<k)-1-U), key=lambda v: (A[v].bit_count(), B[v].bit_count()))
        u = next(bits(A[w]&U))
        a, b = bits(A[u]&A[w])

        def extend(seq, seen, k):
            last = seq[-1]
            required = A[w] & ~seen
            if not required and len(seq)>=low and not (B[last] & (1<<a)):
                finish(A, B, U, k, w, seq)
            if len(seq) == high or (len(seq)>=4 and A[last] & (1<<a)):
                return
            # A known neighbor of the last vertex still required by w must be next.
            forced = A[last] & required
            if forced and forced & (forced-1):
                return
            # All unlabelled vertices are equivalent at this stage. Introduce k first.
            avail = (forced or ((1 << min(k+1,n))-1)) & ~(seen | B[w] | B[last])
            middle = seen ^ (1<<last) ^ (1<<a)
            for x in bits(avail):
                if A[x] & middle:
                    continue
                extend(seq+[x], seen|(1<<x), k+(x==k))
        extend([a,u,b], (1<<a)|(1<<u)|(1<<b), k)

    finish([0]*n, [1<<i for i in range(n)], 0, low+1, 0, list(range(1,low+1)))
    # The automorphism action on ordered triangles is free.
    # With j choices of first vertex there are 2*low*j ordered triangles.
    total = sum((Fraction(m,2*low*j) for j,m in hist.items()),Fraction())
    return total, len(all_classes), hist


def validate(A, low):
    """Independent final checks on all rooted leaves."""
    assert min(t.bit_count() for t in A) == low
    for i, neighbors in enumerate(A):
        assert not (neighbors >> i) & 1
        reach = neighbors & -neighbors
        for v in bits(neighbors):
            assert (A[v] >> i) & 1 and (A[v] & neighbors).bit_count() == 2
        while True:
            new = reach
            for v in bits(reach):
                new |= (A[v] & neighbors)
            if new == reach:
                break
            reach = new
        assert reach == neighbors
    return True


def canonical(A, low):
    """Use a rooted triangle and propagate labels across the dual graph."""
    n = len(A)
    orders = []
    for v in range(n):
        if A[v].bit_count()!=low:
            continue
        for x in bits(A[v]):
            for y in bits(A[v]&A[x]):
                relabelled = [v, x, y]
                known = {tuple(sorted((v,x,y)))}
                queue = [(v,x,y)]
                for a,b,c in queue:
                    for i,j,z in ((a,b,c), (b,c,a), (c,a,b)):
                        w, = bits((A[i] & A[j]) ^ (1<<z))
                        if w not in relabelled:
                            relabelled.append(w)
                        new = tuple(sorted((i,j,w)))
                        if new not in known:
                            queue.append((i,j,w))
                            known.add(new)
                assert len(relabelled)==n
                orders.append(tuple(sum(1<<i for i,z in enumerate(relabelled) if A[w]>>z&1) for w in relabelled))
    return min(orders)


if __name__ == "__main__":
    assert __debug__
    expected = {11:Fraction(9,40),12:Fraction(41,6),13:Fraction(5483,48),14:Fraction(5677,4)}
    for n in expected:
        results = [projective(n,d) for d in (4,5)]
        c = sum(r[0] for r in results)
        assert c == expected[n], (n,c)
        if n<=12:
            # Match the independent, published counts from Adamaszek.
            assert sum(r[1] for r in results)=={11:2,12:14}[n]
        print(n, c, [dict(sorted(r[2].items())) for r in results], flush=True)
