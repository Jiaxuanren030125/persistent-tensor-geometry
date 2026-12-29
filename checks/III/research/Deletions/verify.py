"""Finite checks for Deletions.tex. Uses only exact arithmetic and Python 3.10+."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import prod, comb
import json


def subsets(n):
    return (tuple(i for i in range(n) if mask >> i & 1) for mask in range(1 << n))


def choices(n, k):
    return combinations(range(1, n+1), k)


def comparable(a, b):
    return (a[0] - b[0]) * (a[1] - b[1]) >= 0


def width(points):
    """A sorted planar antichain has strictly increasing x and decreasing y."""
    lengths = {}
    for a in sorted(points):
        lengths[a] = 1 + max((lengths[b] for b in lengths
                              if not comparable(a, b)), default=0)
    return max(lengths.values(), default=0)


# GL_2(F_5) acts on the four source and destination lines of Y.
units = range(1, 5)
src = ((1, 0), (0, 1), (1, 1), (1, 2))
dst = src[:-1] + ((1, 3),)
gl = [(a, b, c, d) for a, b, c, d in product(range(5), repeat=4)
      if (a*d-b*c) % 5]


@lru_cache(None)
def permitted(indices):
    """Admissible restrictions to labels for a common invertible plane map."""
    scalars = set()
    for a, b, c, d in gl:
        tup = []
        for j in indices:
            x, y = src[j]
            u, v = dst[j]
            t = next((t for t in units if
                      (a*x+b*y-t*u) % 5 == (c*x+d*y-t*v) % 5 == 0), 0)
            if not t:
                break
            tup.append(t)
        else:
            scalars.add(tuple(tup))
    return scalars


@lru_cache(None)
def simultaneous(groups):
    # A leaf can have one scalar in several plane components at once.
    return any(all(tuple(t[i] for i in g) in permitted(g) for g in groups)
               for t in product(units, repeat=4))


def isomorphic(B, selected):
    """Solve the actual natural-isomorphism equations for a vertex subset."""
    planes = {x for x in selected if sum(x) >= B}
    labels = [(i, (j, B-1-j)) for i, j in enumerate((0, 1, B-2, B-1))
              if (j, B-1-j) in selected]
    components = []
    while planes:
        block = {planes.pop()}
        while True:
            adjacent = {x for x in planes if any(comparable(x, y) for y in block)}
            if not adjacent:
                break
            block.update(adjacent)
            planes.difference_update(adjacent)
        components.append(tuple(i for i, u in labels if
                                any(comparable(u, v) for v in block)))
    return simultaneous(tuple(sorted(components)))


def check_configurations():
    assert len(gl) == 480
    result = {}
    for B in range(4, 9):
        points = sorted([(i, B-1-i) for i in (0, 1, B-2, B-1)] +
                        [(x, y) for x, y in product(range(B), repeat=2)
                         if x+y in (B, B+1)])
        min_width, distinguish = B+1, 0
        for subset in subsets(len(points)):
            selected = {points[i] for i in subset}
            if isomorphic(B, selected):
                continue
            distinguish += 1
            min_width = min(min_width, width(selected))
            # A nonisomorphic restriction must meet every row and column.
            assert all(len({x[t] for x in selected}) == B for t in range(2))
        assert min_width == max(4, B-1)
        result[str(B)] = dict(subsets=1 << len(points), separated=distinguish,
                              least_width=min_width)
    return result


def check_channels():
    # Direct two-by-two block traces at four levels per block.
    ans = {}
    for a, b in ((1, 2), (1, 3), (2, 3)):
        masks = list(subsets(8))
        direct, simulated = Counter(), Counter()

        def code(parts):
            return tuple(2 if x == 4 else 1 for x in parts if x)

        def obs(s, t, val):
            rows = tuple(i for i in range(2) if s[i] == val)
            cols = tuple(i for i in range(2) if t[i] == val)
            return tuple((i ^ j) for i in rows for j in cols)

        def counts(x):
            left = sum(i < 4 for i in x)
            return left, len(x)-left

        for r, c in product(masks, repeat=2):
            m = len(r)+len(c)
            s, t = counts(r), counts(c)
            # Project the support of the diagonal-adjacency tests.
            P = {(i, j) for i in range(len(r)-1) for j in range(len(c)-1)
                 if r[i]//4 == r[i+1]//4 and c[j]//4 == c[j+1]//4}
            if P:
                for axis, row, groups in ((0, r, s), (1, c, t)):
                    support = {pt[axis] for pt in P}
                    runs = [1]
                    for z in range(len(row)-1):
                        if z in support:
                            runs[-1] += 1
                        else:
                            runs.append(1)
                    assert tuple(runs) == tuple(x for x in groups if x)
            else:
                assert not obs(s, t, 4)
            direct[code(s), code(t), obs(s, t, 4)] += a**m*(b-a)**(16-m)
        weights = ((b-a)**4, b**4-(b-a)**4-a**4, a**4)
        for states in product(range(3), repeat=4):
            s, t = states[:2], states[2:]
            key = tuple(x for x in s if x), tuple(x for x in t if x), obs(s, t, 2)
            simulated[key] += prod(weights[x] for x in states)
        assert direct == simulated and sum(direct.values()) == b**16
        ans[f"{a}/{b}"] = dict(masks=len(masks)**2, outcomes=len(direct))
    return ans


def check_word():
    # Every entry code determines its dimension and labelled line if present.
    cases = 0
    for n in range(1, 6):
        for word in product((0, 1), repeat=n):
            for a, b in ((1, 3), (1, 2), (2, 3)):
                direct, simulated = Counter(), Counter()
                for x, y in product(tuple(subsets(n)), repeat=2):
                    key = (len(x), len(y), tuple(0 if i < j else 3 if i > j
                           else 1+word[i] for i in x for j in y))
                    direct[key] += a**(len(x)+len(y))*(b-a)**(2*n-len(x)-len(y))
                # First choose the union trace, then split retained positions.
                # Conditional denominators cancel its retention numerator.
                for union in subsets(n):
                    for labels in product((1, 2, 3), repeat=len(union)):
                        letters = [word[i] for i in union]
                        x = [i for i, t in enumerate(labels) if t & 1]
                        y = [i for i, t in enumerate(labels) if t & 2]
                        key = (len(x), len(y), tuple(0 if i < j else 3 if i > j
                               else 1+letters[i] for i in x for j in y))
                        mass = (b-a)**(2*(n-len(union)))
                        mass *= prod(a*a if t == 3 else a*(b-a) for t in labels)
                        simulated[key] += mass
                assert direct == simulated and sum(direct.values()) == b**(2*n)
                cases += 1
    return cases


def check_principal():
    out = []
    for n, k, d in ((5, 2, 2), (7, 2, 3)):
        law = Counter()
        for lists in product(choices(n, k), repeat=d):
            union = sorted(set().union(*lists))
            pattern = tuple(tuple(union.index(x) for x in row) for row in lists)
            law[len(union), pattern] += 1
        assert all(count == comb(n, size) for (size, _), count in law.items())
        assert sum(law.values()) == comb(n, k)**d
        out.append(dict(n=n, k=k, d=d, patterns=len(law), tuples=sum(law.values())))
    return out


def gapweight(lists, weights, subtract):
    return prod(z**(v-u-subtract)
                for row, w in zip(lists, weights)
                for v, u, z in zip(row, (0,)+tuple(row), w))


def positions(lists, pattern):
    return {tuple(row[l] for row, l in zip(lists, rank)) for rank in pattern}


def check_generating():
    # Equation for the shared-mask transform. Some entries share several levels.
    cases = 0
    for n, d, pat in ((3, 2, ((0, 0), (0, 1), (1, 0))),
                      (3, 2, ((0, 1), (1, 0))),
                      (2, 3, ((0, 0, 0), (1, 0, 1), (1, 1, 0)))):
        ranklists = list(product(choices(n, 2), repeat=d))
        for p in (F(1, 3), F(3, 5)):
            q = 1-p
            u = tuple((F(j+2, 7), F(-j-1, 8)) for j in range(d))
            Z = tuple(tuple(q+p*t for t in row) for row in u)
            direct, transformed = Counter(), Counter()
            # Use symbolic multilinear coefficients rather than random arrays.
            for original in ranklists:
                key = frozenset(positions(original, pat))
                direct[key] += p**(2*d)*gapweight(original, Z, 1)
            for mask in product(tuple(subsets(n)), repeat=d):
                if min(map(len, mask)) < 2:
                    continue
                weight = prod(p**len(row)*q**(n-len(row)) for row in mask)
                for ranks in product(*(choices(len(row), 2) for row in mask)):
                    inputs = tuple(tuple(a[r-1]+1 for r in rs) for a, rs in zip(mask, ranks))
                    key = frozenset(positions(inputs, pat))
                    transformed[key] += weight*gapweight(ranks, u, 1)
            assert direct == transformed
            cases += 1
    return cases


def check_merge():
    # Each formal edge variable is indexed by its path and its step number.
    # Equality of the full monomial counters detects missing multiplicities.
    result = []
    for n, lengths, rows in ((4, (2, 2), (0, 1)), (4, (2, 2), (0, 0)),
                             (5, (2, 1, 2), (0, 0, 1))):
        paths = list(product(*(choices(n, k) for k in lengths)))
        orders = set()
        a, b = Counter(), Counter()

        def bits(lst):
            return frozenset((r, i) for r, seq in zip(rows, lst) for i in seq)

        for lst in paths:
            powers = tuple(v-u for seq in lst for v, u in zip(seq, (0,)+seq))
            a[bits(lst), powers] += 1
            names = sorted(set().union(*lst))
            orders.add(tuple(tuple(names.index(i)+1 for i in seq) for seq in lst))
        for order in orders:
            size = max(max(s) for s in order)
            edges = [(u, v) for seq in order for v, u in zip(seq, (0,)+seq)]
            for levels in choices(n, size):
                gaps = [v-u for v, u in zip(levels, (0,)+levels)]
                powers = tuple(sum(gaps[u:v]) for u, v in edges)
                lst = [tuple(levels[i-1] for i in s) for s in order]
                b[bits(lst), powers] += 1
        assert a == b
        result.append(dict(weak_orders=len(orders), assignments=len(paths)))
    return result


def check_windows():
    # All symbolic gap powers and all expanded lists are compared exactly.
    tests = []
    for n, width_, k in ((5, 2, 3), (7, 3, 3), (8, 3, 4), (8, 4, 4)):
        weights = tuple(F(i+1, 2*k+3) for i in range(k))
        direct, expanded = Counter(), Counter()
        for starts in choices(n, k):
            windows = tuple(tuple(range(t, t+width_)) for t in starts)
            direct[windows] += gapweight((starts,), (weights,), 0)
        for rho in product(range(1, width_+1), repeat=k-1):
            offsets = [0]
            for r in rho:
                offsets.append(offsets[-1]+r)
            size = width_+sum(rho)
            Z = [F(0)]*size
            Z[0] = weights[0]
            for j, t in enumerate(rho, 1):
                if t == width_:
                    Z[offsets[j]] = weights[j]
            scalar = prod(z**t for z, t in zip(weights, (1,)+rho))
            for levels in choices(n+width_-1, size):
                coef = scalar*gapweight((levels,), (Z,), 1)
                if coef:
                    windows = tuple(levels[i:i+width_] for i in offsets)
                    expanded[windows] += coef
        assert direct == expanded
        tests.append(dict(side=n, width=width_, selected=k, terms=len(direct)))
    return tests


def check_planar():
    # All commuting zero patterns on a 3 by 3 square grid, cycle rank over F2.
    n = 3
    vertices = list(product(range(n), repeat=2))
    edges = [(v, w) for v in vertices for w in vertices if
             w in ((v[0]+1, v[1]), (v[0], v[1]+1))]
    squares = []
    for i, j in product(range(n-1), repeat=2):
        a, b, c, d = (i, j), (i+1, j), (i, j+1), (i+1, j+1)
        squares.append(tuple(sum(1 << edges.index(e) for e in pair) for pair in
                             (((a, b), (b, d)), ((a, c), (c, d)))))

    def rank(vectors):
        basis = {}
        for x in vectors:
            while x:
                lead = x.bit_length()
                if lead not in basis:
                    basis[lead] = x
                    break
                x ^= basis[lead]
        return len(basis)

    valid = 0
    for m in range(1 << len(edges)):
        if any((m & a == a) != (m & b == b) for a, b in squares):
            continue
        valid += 1
        incidence = [(1 << vertices.index(u)) | (1 << vertices.index(v))
                     for k, (u, v) in enumerate(edges) if m >> k & 1]
        faces = [a | b for a, b in squares if a & m == a]
        assert rank(faces) == len(incidence)-rank(incidence)
    return valid


def check_cycles():
    """Check every induced comparability and every one-level deletion."""
    examples, cuts = 0, 0
    for d, n in product(range(3, 7), range(2, 8)):
        N = n-1
        vertices = set()
        for i, r, t in product(range(d), range(N), range(2)):
            v = [0]*d
            v[i], v[(i+1) % d] = N-r, r+t
            vertices.add(tuple(v))
        assert len(vertices) == 2*d*N
        adj = {v: {w for w in vertices if w != v and
                   (all(x <= y for x, y in zip(v, w)) or
                    all(x >= y for x, y in zip(v, w)))} for v in vertices}
        assert all(len(row) == 2 for row in adj.values())
        seed = next(iter(vertices))
        seen, queue = {seed}, [seed]
        while queue:
            for v in adj[queue.pop()]-seen:
                queue.append(v)
                seen.add(v)
        assert seen == vertices
        for axis, level in product(range(d), range(n)):
            residual = {v for v in vertices if v[axis] != level}
            assert len(residual) < len(vertices)
            while residual:
                end = next(v for v in residual if len(adj[v] & residual) <= 1)
                residual.remove(end)
            cuts += 1
        examples += 1
    return dict(examples=examples, cuts=cuts)


def main():
    result = dict(plane=check_configurations(), blocks=check_channels(),
                  words=check_word(), principal=check_principal(), raw_patterns=check_generating(),
                  merged=check_merge(), consecutive=check_windows(),
                  thin_commuting=check_planar(), cycles=check_cycles())
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
