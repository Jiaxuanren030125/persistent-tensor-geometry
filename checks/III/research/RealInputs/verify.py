"""Finite checks for RealInputs.tex. Run with Python 3.10 or newer.

These examples test incidence arithmetic, the flag comparisons, the tree,
the zero boundary and the two types of rank tests. They do not decide the
general quantified problem or test the optional large-gap theorem.
"""
from functools import lru_cache
from itertools import combinations, product


def check_incidence():
    count = 0
    for p in (2, 3, 5, 7):
        def cross(u, v):
            w = tuple((u[(i+1) % 3]*v[(i+2) % 3]
                       - u[(i+2) % 3]*v[(i+1) % 3]) % p for i in range(3))
            assert any(w), (p, u, v)
            inv = pow(next(x for x in w if x), -1, p)
            return tuple(x*inv % p for x in w)

        o, x, y = (1, 0, 0), (0, 1, 0), (0, 0, 1)
        x_axis, y_axis, inf = cross(o, x), cross(o, y), cross(x, y)
        d = cross(cross((1, 1, 0), (1, 0, 1)), inf)
        plus = cross(cross(o, (1, 1, 1)), inf)
        for s, t in product(range(p), repeat=2):
            ps, pt = (1, s, 0), (1, t, 0)
            qt = cross(cross(pt, d), y_axis)
            assert qt == (1, 0, t)
            st = cross(cross(ps, y), cross(qt, x))
            assert st == (1, s, t)
            assert cross(cross(st, d), x_axis) == (1, (s+t) % p, 0)
            one_t = cross(cross((1, 1, 0), y), cross(qt, x))
            prod = cross(cross(one_t, o), cross(ps, y))
            assert prod == (1, s, s*t % p)
            neg = cross(cross(ps, plus), y_axis)
            assert cross(cross(neg, d), x_axis) == (1, -s % p, 0)
            count += 1
    return count


def check_product_blocks():
    count = 0
    for p in (2, 3, 5, 7):
        for s in range(1, p):
            u = pow(s, -1, p)
            for x, y, z in product(range(p), repeat=3):
                a = ((s, x, z), (0, s, y), (0, 0, s))
                b = ((u, -x*u*u, (x*y-s*z)*u**3), (0, u, -y*u*u), (0, 0, u))
                for i, j in product(range(3), repeat=2):
                    assert sum(a[i][k]*b[k][j] for k in range(3)) % p == (i == j)
                assert (b[0][2] % p == 0) == (x*u*y*u % p == z*u % p)
                count += 1
    return count


# Binary vectors are integers. A matrix is its tuple of column vectors.
def basis(n):
    return tuple(1 << j for j in range(n))


def rank(cols):
    pivots = {}
    for v in cols:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def kernel(cols):
    pivots = {}
    for j, col in enumerate(cols):
        v, w = col, 1 << j
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v, w
                break
            u, z = pivots[i]
            v, w = v ^ u, w ^ z
        if not v:
            yield w


def span(cols):
    s = {0}
    for x in cols:
        s |= {x ^ y for y in s}
    return s


def apply(cols, x):
    result = 0
    while x:
        bit = x & -x
        result ^= cols[bit.bit_length()-1]
        x ^= bit
    return result


@lru_cache(maxsize=None)
def compose(b, a):
    return tuple(apply(b, x) for x in a)


def check_comparison():
    # U has dimension two. The two fixed tests force the two diagonal
    # lines of H. The last test gives R(a,b) iff a[1] equals b[0].
    labels = tuple(product(range(2), repeat=2))
    flags = {}
    for a in labels:
        fs = []
        for bit in a:
            for part in ((1, 2), (4, 8)):
                other = (4, 8) if part == (1, 2) else (1, 2)
                graph = tuple(x | (x << 4)*bit for x in part)
                fs.append((graph, span(graph + other + tuple(x << 4 for x in other))))
        fs.append(((1,), span((1, 2, 4))))
        fs.append(((8,), span((2, 4, 8))))
        fs.append(((1+2*a[1],), span((1, 2, 4+8*a[0]))))
        flags[a] = fs

    def fits(table, a, b):
        for (src, _), (_, dst) in zip(flags[a], flags[b]):
            for x in src:
                value = table[x & 15] | (table[x >> 4] << 4)
                if value not in dst:
                    return False
        return True

    successful = set()
    count = 0
    for c in product(range(1, 16), repeat=4):
        if rank(c) != 4:
            continue
        count += 1
        f = [apply(c, x) for x in range(16)]
        g = [0]*16
        for i, x in enumerate(f):
            g[x] = i
        for a, b in product(labels, repeat=2):
            if fits(f, a, b) and fits(g, b, a):
                successful.add((a, b))
    expected = {(a, b) for a, b in product(labels, repeat=2)
                if a == b or (a[1] == b[0] and a[0] == b[1])}
    assert successful == expected and count == 20160
    return count, len(successful)


def construction(length, bit):
    # Six leaves. Two separate equality tests, each with a private leaf.
    # Leaf 0 is the moving point, leaf 2 is the constant point.
    n = 1+6*length
    e = basis(3*n)
    paths = [list(range(1+i*length, 1+(i+1)*length)) for i in range(6)]
    blocks = [e[3*i:3*i+3] for i in range(n)]
    edges = []
    for path in paths:
        for u, v in zip([0]+path, path):
            edges.append(tuple(x ^ y for x, y in zip(blocks[u], blocks[v])))
    pts = [((1+(2*bit if i < 2 else 0)) << (3*paths[i][-1]),) for i in range(4)]
    upper = [(3, tuple((x >> (3*i)) & 7 for x in e)) for i in range(n)]
    for i, j, r, a in ((0, 1, 4, bit), (2, 3, 5, 0)):
        supp = [0]+paths[i]+paths[j]+paths[r]
        images = tuple(y for l in range(n)
                       for y in ((a, 1, 2) if l in supp else (0, 0, 0)))
        upper.append((2, images))
    return blocks, edges, pts, upper


def tensor(x, y, n):
    result = 0
    while x:
        bit = x & -x
        result |= y << (n*(bit.bit_length()-1))
        x ^= bit
    return result


def check_tree(length):
    families = []
    tables = []
    for a in (0, 1):
        blocks, edges, pts, upper = construction(length, a)
        lower = blocks + edges + pts
        families.append(lower)
        tables.append([[rank(compose(q, u)) for u in lower] for _, q in upper])
        for d, q in upper:
            assert d == rank(q)
            images = [span(compose(q, u)) for u in lower]
            assert all(x <= y or y <= x for x, y in combinations(images, 2))
        for (r, u), (s, v) in combinations(upper, 2):
            assert rank(x | (y << r) for x, y in zip(u, v)) == r+s
        n = 3*len(blocks)
        powers = [tensor(x, y, n) for U in blocks+edges for x in U for y in U]
        assert rank(powers) == len(powers)
        path = edges[:length]+edges[2*length:3*length]
        assert rank(x for u in path+[pts[0], pts[2]] for x in u) == 6*length+1+a
    assert tables[0] == tables[1]
    count = 0
    for k in range(1, 2*length+2):
        for indices in combinations(range(len(families[0])), k):
            values = [rank(x for i in indices for x in family[i]) for family in families]
            assert values[0] == values[1]
            count += 1
    return count


def limit_image(vertices, dims, arrows):
    # Limit as a kernel. Present the colimit by the usual edge relations.
    offset, total = {}, 0
    for i in vertices:
        offset[i] = total
        total += dims[i]
    equation_columns = [0]*total
    relations, start = [], 0
    for (i, j), m in arrows.items():
        if i not in offset or j not in offset:
            continue
        for p, x in enumerate(m):
            equation_columns[offset[i]+p] |= x << start
            relations.append((1 << (offset[i]+p)) ^ (x << offset[j]))
        for p in range(dims[j]):
            equation_columns[offset[j]+p] |= 1 << (start+p)
        start += dims[j]
    k = vertices[0]
    proj = ((1 << dims[k])-1) << offset[k]
    lift = [x & proj for x in kernel(equation_columns)]
    return rank(relations+lift)-rank(relations)


def check_intervals():
    data = []
    for bit in (0, 1):
        blocks, edges, pts, upper = construction(1, bit)
        lower = [blocks[0], edges[0], edges[2], pts[0], pts[2]]
        dims = list(map(len, lower))+[3*len(blocks), 2, 2]
        arrows = {(i, 5): u for i, u in enumerate(lower)}
        for j, (_, q) in enumerate(upper[-2:], 6):
            arrows[5, j] = q
            for i, u in enumerate(lower):
                arrows[i, j] = compose(q, u)
        data.append((dims, arrows))
    intervals = 0
    for mask in range(1, 256):
        points = [i for i in range(8) if mask >> i & 1]
        connected = len(points) == 1 or 5 in points or min(points) < 5 < max(points)
        if not connected:
            continue
        convex = 5 in points or not (min(points) < 5 < max(points))
        ranks = [limit_image(points, *params) for params in data]
        if convex:
            assert ranks[0] == ranks[1], (points, ranks)
            intervals += 1
        if points == [0, 6, 7]:
            assert ranks == [2, 1], ranks
    return intervals


def check_grid():
    # Actual zero-extended integer squares. All lower labels here last one
    # level, while blocks and signed diagonals last two. Test the positive
    # comparison given by identity on the common ambient space.
    modules = []
    for bit in (0, 1):
        blocks, edges, points, upper = construction(1, bit)
        lower = blocks+edges+points
        n, m = 3*len(blocks), len(lower)
        center = 3*m+6
        s = 2*center+len(upper)+1
        leaves = [(3*i, 3*(m-1-i)) for i in range(m)]
        top = {(center+j, center+len(upper)+1-j): ('q', d, q)
               for j, (d, q) in enumerate(upper, 1)}
        full = ('f', n, basis(n))
        zero = ('z', 0, ())
        nodes = {}
        for x in range(s+1):
            for y in range(s+1):
                if x+y >= s:
                    nodes[x, y] = top.get((x, y), zero)
                    continue
                active = [(i, max(x-u, y-v)) for i, (u, v) in enumerate(leaves)
                          if x >= u and y >= v]
                result = full if active else zero
                if len(active) == 1:
                    i, t = active[0]
                    if t < (2 if i < m-len(points) else 1):
                        result = ('p', len(lower[i]), lower[i])
                nodes[x, y] = result
        modules.append(nodes)

    @lru_cache(maxsize=None)
    def arrow(src, dst):
        t, r, a = src
        u, h, b = dst
        if t == 'z' or u == 'z':
            return (0,)*r
        if u == 'q':
            return compose(b, a)
        if u == 'f':
            return a
        assert t == 'p' and a == b
        return basis(h)

    def node(i, x, y):
        return modules[i].get((x, y), zero)

    for i in (0, 1):
        for (x, y), src in modules[i].items():
            q = node(1-i, x+1, y+1)
            b = node(i, x+2, y+2)
            assert compose(arrow(q, b), arrow(src, q)) == arrow(src, b)
            paths = []
            for dx, dy in ((1, 0), (0, 1)):
                p1 = node(i, x+dx, y+dy)
                q1 = node(1-i, x+dx+1, y+dy+1)
                paths.append(compose(arrow(p1, node(i, x+1, y+1)), arrow(src, p1)))
                assert compose(arrow(q, q1), arrow(src, q)) == compose(arrow(p1, q1),
                                                                       arrow(src, p1))
            assert paths[0] == paths[1]
    return 2*(s+1)**2


def check_metrics():
    count = 0
    for entries in product(range(1, 4), repeat=6):
        f = [[0]*4 for _ in range(4)]
        for (i, j), v in zip(combinations(range(4), 2), entries):
            f[i][j] = f[j][i] = v
        if any(f[i][k] > f[i][j]+f[j][k] for i, j, k in product(range(4), repeat=3)):
            continue
        rows = []
        for a in range(4):
            rows.append([])
            for row in f:
                order = sorted(range(4), key=lambda i: row[i])
                order.remove(a)
                rows[a].extend(row[i] for i in [a]+order)
        for a, b in combinations(range(4), 2):
            assert f[a][b] == max(abs(x-y) for x, y in zip(rows[a], rows[b]))
        count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("Projective arithmetic cases", check_incidence())
    print("Product blocks", check_product_blocks())
    print("GL(4,2) matrices and accepted ordered pairs", check_comparison())
    print("Incoming subsets at path lengths one and two", check_tree(1), check_tree(2))
    print("Convex intervals on the eight-vertex restriction", check_intervals())
    print("Vertices checked on the two zero-extended squares", check_grid())
    print("Four-point integer metrics checked", check_metrics())
    print("All finite checks passed")
