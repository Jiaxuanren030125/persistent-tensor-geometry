"""Exact finite checks for Memory.tex.  Python 3.10+, standard library only."""
from fractions import Fraction as F
from itertools import combinations, product


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            j = x.bit_length() - 1
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)


def members(basis):
    space = [0]
    for v in basis:
        space += [x ^ v for x in space]
    return space


def mask(basis):
    return sum(1 << x for x in set(members(basis)))


def multiply(a, b):  # F_4 = F_2[t]/(t^2+t+1)
    c = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
    return c ^ (7 if c & 4 else 0)


def arrangement(ell):
    # All five projective Vandermonde columns, put the first ell on the axes.
    columns = []
    for a in range(4):
        col = [1]
        while len(col) < ell:
            col.append(multiply(a, col[-1]))
        columns.append(col)
    columns.append([0] * (ell - 1) + [1])
    blocks = [tuple(1 << (2*j+k) for k in range(2)) for j in range(ell)]
    e = 1 << (2*ell)
    # Express each column in the basis of the initial columns by exhaustive search.
    def combination(coeff):
        result = [0] * ell
        for a, col in zip(coeff, columns[:ell]):
            result = [x ^ multiply(a, y) for x, y in zip(result, col)]
        return tuple(result)
    inverse = {combination(c): c for c in product(range(4), repeat=ell)}
    assert len(inverse) == 4**ell
    moving = []
    for col in columns[ell:]:
        c = inverse[tuple(col)]
        f, g = [sum(multiply(a, v) << (2*j) for j, a in enumerate(c)) for v in (1, 2)]
        moving.append((e ^ f ^ g, f, g))
    for spaces in combinations(blocks + [a[1:] for a in moving], ell):
        assert rank(x for row in spaces for x in row) == 2*ell
    markers = blocks + [(a,) for pair in blocks for a in members(pair) if a] + [(1 ^ e,)]
    return blocks, moving, markers


def flags(uv, position):
    order = list(uv[1:])
    order.insert(position, uv[0])
    return tuple(order)


def end_dimension(spaces, r):
    constraints = []
    for space in spaces:
        for z in range(1, 1 << r):
            if all((z & x).bit_count() % 2 == 0 for x in space):
                for x in space:
                    constraints.append(sum(z << (r*j) for j in range(r) if (x >> j) & 1))
    return r*r - rank(constraints)


def check_grid(ell):
    blocks, moving, markers = arrangement(ell)
    r, d = 2*ell+1, len(moving)
    W = sum(blocks, ())
    grid = list(product(range(3), repeat=d))
    arm_sets = list(combinations(range(d+len(markers)), ell))
    all_sets = []
    for index in grid:
        orders = [flags(a, k) for a, k in zip(moving, index)]
        values = markers + [a[:t] for a in orders for t in range(1, 4)]
        assert end_dimension(values, r) == 1
        all_sets.append([mask(v) for v in values])
        # A linear isomorphism extending the prescribed order maps exists iff
        # the two lists and their graph in the direct sum have the same rank.
        for arms in arm_sets:
            pairs = []
            for i in arms:
                if i < d:
                    pairs += list(zip(orders[i], moving[i]))
                else:
                    pairs += [(a, a) for a in markers[i-d]]
            assert rank(x for x, _ in pairs) == rank(y for _, y in pairs) == rank(
                x ^ (y << r) for x, y in pairs)
        for i, k in enumerate(index):
            for t in range(3):
                assert rank(W + orders[i][:t+1]) == r - 1 + (k <= t)
    # Exhaust all subsets of the nontrivial values via closure, retaining
    # each tuple of actual intersection spaces only once.
    closure = {((1 << (1 << r))-1,) * len(grid)}
    for slot in zip(*all_sets):
        closure |= {tuple(a & b for a, b in zip(previous, slot)) for previous in closure}
    for intersection in closure:
        assert len({x.bit_count() for x in intersection}) == 1

    eighths = [F(j, 8) for j in range(17)]
    def times(s):
        return [s] + [j-min(1, max(0, s-j+1)) for j in (1, 2)]
    def space(a, s, time):
        return tuple(v for v, b in zip(a, times(s)) if b <= time)
    comparisons = 0
    for a, s in product(moving, eighths):
        def observed(t):
            return rank(W + space(a, s, 2-t))
        boundaries = sorted({F(-1), F(0), F(2), F(3)} | {2-b for b in times(s)})
        integral = 0
        for left, right in zip(boundaries, boundaries[1:]):
            t = (left+right)/2
            for u in (left, t, right):
                assert observed(u) == r-1+(u <= 2-s)
            if 0 < t < 2:
                integral += (right-left)*observed(t)
        assert 2*r-1-integral == s-1
        for other in eighths:
            b = abs(s-other)
            for t in times(s):
                V = space(a, other, t+b)
                assert rank(V + space(a, s, t)) == len(V)
                comparisons += 1
    print(f"ell={ell} d={d} r={r} grid={len(grid)} "
          f"simultaneous_restrictions={len(grid)*len(arm_sets)} "
          f"intersection_tuples={len(closure)} shifted_inclusions={comparisons}")


def check_complex(ell):
    blocks, moving, markers = arrangement(ell)
    r = 2*ell+1
    vectors = sum(moving + markers, ())
    edges, triangles = {}, []
    labels = iter(range(1, 100000))
    def edge(u, v):
        assert u != v
        return 1 << edges.setdefault(tuple(sorted((u, v))), len(edges))
    def face(a, b, c):
        triangles.append(edge(a, b) ^ edge(b, c) ^ edge(c, a))
    loops = [[0, next(labels), next(labels)] for _ in range(r+len(vectors))]
    def pairs(cycle):
        return zip(cycle, cycle[1:] + cycle[:1])
    cycles = [sum(edge(a, b) for a, b in pairs(loop)) for loop in loops]
    for j, vector in enumerate(vectors):
        word = loops[r+j][:] + sum([loops[i] for i in range(r) if (vector >> i) & 1], [])
        z = [next(labels) for _ in word]
        apex = next(labels)
        for (a, b), (c, d) in zip(pairs(word), pairs(z)):
            face(a, b, c)
            face(c, b, d)
            face(apex, c, d)
    vertices = next(labels)  # vertex 0 also present
    assert len(triangles) == rank(triangles)
    assert len(edges)-vertices+1-len(triangles) == r
    assert rank(triangles + cycles[:r]) == len(triangles)+r
    for j, vector in enumerate(vectors):
        z = cycles[r+j]
        for i in range(r):
            if (vector >> i) & 1:
                z ^= cycles[i]
        assert rank(triangles+[z]) == len(triangles)
    print(f"ell={ell} terminal_complex_VEF={vertices},{len(edges)},{len(triangles)} "
          f"H1={r} H2=0 checked_relations={len(vectors)}")


def check_scales():
    # Audit the numerical margins in the tube bound at the largest plane
    # dimension and block length allowed for each sampled precision exponent.
    count = 0
    for d, omega in product((256, 512, 1024, 2048), (F(1, 4), F(1, 8), F(1, 16))):
        a = omega*d
        j = int(a/4)-2
        for k in range(2, int(2*(1-2*omega)*d)+1):
            kappa = F(k, 2)
            m = max(1, int(a/(4*kappa)))
            assert j >= 0 and j+m < a and m <= a/4
            assert kappa*m <= (1-2*omega)*d
            assert d-j-kappa*m-a/2+omega*(j-a+m) >= omega*d
            count += 1
    print(f"two_scale_exponent_checks={count}")


def check_displacements():
    delta = F(1, 1024)
    def doubled(k, e):
        old = [F(t) for t in (1, 2, 3) for _ in (0, 1)]
        new = [t + sign*abs(e) for t in (1, 2, 3) for sign in (-1, 1)]
        j = 2*k
        new[j], new[j+1] = old[j]+e, old[j]-e
        assert max(abs(a-b) for a, b in zip(old, new)) <= delta
        assert new[j]-2 == k-1+e
        return sorted(new)
    trials = ties = 0
    for a, b, c in product(range(-4, 5), range(-2, 3), range(-2, 3)):
        row = [F(a, 512), F(b), F(c)]
        norm = sum(map(abs, row))
        can_hide = abs(row[0]) <= 2*delta*norm
        scale = row[0]/(2*norm) if can_hide and norm else F(0)
        e = [scale*((g > 0)-(g < 0)) for g in row]
        v = [1-e[0], -e[1], -e[2]]
        for i in range(3):
            assert doubled(1, e[i]) == doubled(1+(i == 0), -e[i])
        y0 = sum(g*x for g, x in zip(row, e))
        y1 = sum(g*x for g, x in zip(row, v))
        assert (y0 == y1) == can_hide
        trials += 1
        ties += can_hide
    print(f"double_slot_rows={trials} hidden_pairs={ties}")


def check_clouds():
    # Every four-vertex labelled graph, exact rational gap and displacements.
    from math import isqrt
    n, bound = 4, 10
    scale = 16*n*(bound+1)
    threshold = isqrt((2*n-1)*scale**2)
    assert (threshold-2)**2 > 2*(n-1)*scale**2+8*bound**2
    assert (threshold+2)**2 < 2*n*scale**2
    edges = list(combinations(range(n), 2))
    count = 0
    for graph in range(1 << len(edges)):
        codes = [0]*n
        slot = 0
        for k, (i, j) in enumerate(edges):
            if (graph >> k) & 1:
                codes[i] |= 1 << slot
                codes[j] |= 1 << slot
                slot += 1
        for i in range(n):
            for _ in range(n-codes[i].bit_count()):
                codes[i] |= 1 << slot
                slot += 1
        assert slot <= n**2
        for shift in product((-1, 0, 1), repeat=n):
            for k, (i, j) in enumerate(edges):
                sq = (codes[i] ^ codes[j]).bit_count()*scale**2
                sq += (i-j + shift[i]-shift[j])**2 + (2*i-2*j)**2
                assert (sq <= threshold**2) == bool((graph >> k) & 1)
                count += 1
    print(f"fixed_rips_threshold_squared_distance_checks={count}")


if __name__ == "__main__":
    check_clouds()
    check_scales()
    check_displacements()
    for arity in (2, 3):
        check_grid(arity)
        check_complex(arity)
    print("Exact F2 finite checks passed. No statistical asymptotic claim is tested.")
