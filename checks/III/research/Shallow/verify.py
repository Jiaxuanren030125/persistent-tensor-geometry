"""Finite regression checks for the binary examples in Shallow.tex, Python 3.10+.

All F2 matrices use nonnegative integers for columns, low bit first.
These tests are independent of the asymptotic circuit inputs.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import ceil, factorial, log, prod, sqrt
from random import Random

rng = Random(271828)


def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def xor_all(words):
    x = 0
    for y in words:
        x ^= y
    return x


def dot(x, y):
    return (x & y).bit_count() % 2


def basis(columns):
    pivots = {}
    for c in columns:
        while c:
            j = c.bit_length() - 1
            if j not in pivots:
                pivots[j] = c
                break
            c ^= pivots[j]
    return pivots


def rank(columns):
    return len(basis(columns))


def reduce_mod(c, pivots):
    for j in sorted(pivots, reverse=True):
        if c >> j & 1:
            c ^= pivots[j]
    return c


def relations(columns):
    pivots = {}
    for i, c in enumerate(columns):
        rel = 1 << i
        while c:
            j = c.bit_length() - 1
            if j not in pivots:
                pivots[j] = (c, rel)
                break
            w, z = pivots[j]
            c ^= w
            rel ^= z
        else:
            yield rel


def transpose(rows, width):
    return [sum(((row >> i) & 1) << j for j, row in enumerate(rows))
            for i in range(width)]


def kron(factors, size):
    val = 1
    for f in factors:
        val = xor_all(f << (size * i) for i in positions(val))
    return val


# A punctured binary simplex code. Its length is too small for the
# asymptotic choice h=floor(m/6). Check the actual hypotheses explicitly.
H = list(range(4, 16))
m, h = len(H), 4
r, L = m - h, m + 1
D = r + 2
u, z = 1 << r, 2 << r
Arows = list(relations(H))
A = transpose(Arows, m)
words = range(1 << m)
syndromes = range(1 << h)


def syn(x):
    return xor_all(H[i] for i in positions(x))


def mask(w):
    return sum(dot(v, w) << i for i, v in enumerate(H))


C = [mask(w) for w in syndromes]
d = min(c.bit_count() for c in C[1:])
classes = [[x for x in words if syn(x) == s] for s in syndromes]
samples = [row[0] for row in classes]
assert rank(H) == h and len(set(H)) == m and 0 not in H
assert d > h + 1 and d > 5 and d > m / 5
assert all(c & f for c in C[1:] for f in C[1:])
assert rank(A) == r
assert all(not xor_all(A[i] for i in positions(c)) for c in C)
assert all(rank(A[i] for i in positions(c)) == c.bit_count() - 1 for c in C[1:])


def vals(x):
    return [a ^ (z if x >> i & 1 else 0) for i, a in enumerate(A)]


def leaves(x):
    return [[1 << i for i in range(r)] + [z]] + [[u, v] for v in vals(x)] + [[u ^ z]]


def hom_dimension(x, y):
    # Every h rows of the annihilator of the target impose h T source = 0.
    equations = []
    for src, tgt in zip(leaves(x), leaves(y)):
        for functional in relations(transpose(tgt, D)):
            for v in src:
                equations.append(xor_all(v << (D * i) for i in positions(functional)))
    return D * D - rank(equations)


for s, t in product(syndromes, repeat=2):
    assert hom_dimension(rng.choice(classes[s]), rng.choice(classes[t])) == (
        2 if s == t == 0 else int(not s or not t or s == t))
print(f"Binary example m={m}, h={h}, D={D}, minimum weight={d}")
print("All 256 syndrome pairs passed independent Hom equations")


def check_restrictions():
    # Compare all retained labels with the unlifted representative.
    shear_values = [sum(dot(a,c) << i for i,a in enumerate(A)) for c in range(1 << r)]
    assert set(shear_values) == set(classes[0])
    for retained in words:
        indices = tuple(positions(retained))
        proj_rank = rank(A[i] for i in indices)
        image_signatures = {f & retained for f in shear_values}
        for s, x in enumerate(samples):
            same = (x & retained) in image_signatures
            vs = vals(x)
            assert same == (rank(vs[i] for i in indices) == proj_rank)
            assert same == all(not dot(w, s) for w in syndromes if not C[w] & ~retained)
    for s in syndromes:
        if not s:
            continue
        delta = min(c.bit_count() for w, c in enumerate(C) if dot(s, w))
        rho = min(x.bit_count() for x in classes[s])
        bad = {c for w, c in enumerate(C) if dot(s, w)}
        assert delta == min(j.bit_count() for j in words if any(c & ~j == 0 for c in bad))
        assert rho == min(j.bit_count() for j in words if all(c & j for c in bad))
    print("All 65,536 class and restriction combinations passed both criteria")
    print("All 15 nonzero differences passed the witness and deletion minima")


def slice_rank(x, active, k):
    P = D ** k
    def matrices():
        for i in range(L + 2):
            for j in range(P):
                yield (1 | 1 << P) << (P * i + j)
        for i in positions(active):
            for factors in product([u, vals(x)[i]], repeat=k):
                col = kron(factors, D)
                yield (col | (col << P) | (col << (2 * P))) << (P * (i + 1))
    return rank(matrices())


def signed_rank(x, active, k):
    n = active.bit_count()
    return ((L + 2) * D ** k +
            (1 + ((1 << k) - 1) * n - k + k * dot(x, active) if n else 0))


def check_tensors():
    for x in samples:
        for j in (2, 3, 4):
            assert rank(kron([v] * j, D) for v in vals(x) + [z]) == m + 1
    count = 0
    for k in [1, 2]:
        for x in samples:
            for c in C:
                assert slice_rank(x, c, k) == signed_rank(x, c, k)
                count += 1
    for x in samples[0:2]:
        for c in C[1:3]:
            assert slice_rank(x, c, 3) == signed_rank(x, c, 3)
            count += 1
    print(f"All {count} actual two-slice block ranks matched the formula")
    for k in range(1, 33):
        digit = (k & -k).bit_length() - 1
        for s, x in enumerate(samples):
            phases = [(-1) ** (((signed_rank(x, c, k) ^ signed_rank(0, c, k))
                                >> digit) & 1) for c in C]
            amplitudes = [sum(phases[w] * (-1) ** dot(w, t) for w in syndromes)
                          for t in syndromes]
            assert amplitudes == [len(C) * int(s == t) for t in syndromes]
    print("The coherent bit extraction and Walsh transform passed 512 cases")


def walsh(values):
    out = values.copy()
    j = 1
    while j < len(out):
        for i in range(0, len(out), j * 2):
            for k in range(i, i + j):
                out[k], out[k + j] = out[k] + out[k + j], out[k] - out[k + j]
        j *= 2
    return out


def check_character_queries():
    spectrum = []
    for s in syndromes:
        spec = walsh([int(syn(x) == s) for x in words])
        assert {i for i, v in enumerate(spec) if v} == set(C)
        assert all(spec[c] == (1 << r) * (-1) ** dot(s, w) for w, c in enumerate(C))
        spectrum.append(spec)
    for s, t in combinations(syndromes, 2):
        distance = min(i.bit_count() for i in words if spectrum[s][i] != spectrum[t][i])
        assert distance == min(c.bit_count() for w, c in enumerate(C) if dot(s ^ t, w))
    nums = []
    pivots = basis(C)
    for q in range(m + 1):
        largest = max(sum((b ^ c).bit_count() <= q for c in C) for b in words)
        histogram = Counter()
        for x in words:
            if x.bit_count() <= q:
                histogram[reduce_mod(x, pivots)] += 1
        assert largest == max(histogram.values())
        nums.append(largest)
    assert nums[-1] == len(C) and nums == sorted(nums)
    print("Walsh supports and 120 first separating degrees passed")
    print("Recovery numerator for q=0,...,12 over denominator 16", nums)


def check_orbits():
    count = 0
    for kappa in range(1, 9):
        for a in product(range(-1, 2), repeat=kappa):
            multiplicity = Counter(a)
            orbit = factorial(kappa) // prod(factorial(t) for t in multiplicity.values())
            assert orbit in (1, kappa) or 2 * orbit >= kappa * (kappa - 1)
            for sign in (-1, 1):
                possible = 0
                for i in range(kappa):
                    v = list(a)
                    v[i] += sign
                    possible += len(set(v)) == 1
                assert possible <= 1
            count += 1
    print(f"Orbit and diagonal weight tests passed for {count} integer weights")


def shift(point, a):
    return (point[0] + a, point[1] + a)


def active(point):
    i, j = (x // 16 for x in point)
    grade = i + j
    if min(i, j) < 0 or not L <= grade <= L + 4:
        return None
    return ("source", i) if grade == L else ("ambient",)


def interp(point, a):
    return active(shift(point, a)) if active(shift(point, -a)) else None


def check_shifts():
    # Measure shifts in sixteenths of a cell, including the exact midpoint.
    n = 0
    for e in range(8):
        for grade in range(L, L + 3):
            for i in range(grade + 1):
                g = (16 * i, 16 * (grade - i))
                assert active(shift(g, 2 * e)) == active(g)
                assert active(shift(g, 4 * e))
                assert active(shift(g, 8 + e)) == active(shift(g, 8 - e)) == active(g)
                assert active(shift(g, 24 - e)) == active(shift(g, 24 + e)) == ("ambient",)
        for a in range(9):
            p = shift((16, 16 * (L - 1)), a)
            assert interp(p, a)
            for b in range(a + 1, 9):
                for eps in range(b - a):
                    assert not interp(shift(p, eps), b)
                    assert interp(shift(p, 2 * eps), a)
    for _ in range(20000):
        i = rng.randrange(-1, 16 * (L + 5))
        p = (i, rng.randrange(16 * (L - 1), 16 * (L + 6)) - i)
        a, b = sorted(rng.choices(range(9), k=2))
        diff = b - a
        assert interp(p, 8) in (None, ("ambient",))
        for c1, c2 in ((a, b), (b, a)):
            if interp(p, c1) and interp(shift(p, 2 * diff), c1):
                assert interp(shift(p, diff), c2)
            if c1 == b and interp(p, c1):
                assert interp(shift(p, diff), c2) == interp(p, c1)
        n += 1
    print(f"Exact shift endpoints and {n} sampled interpolation returns passed")


def check_chebyshev():
    # Compute T_t(x/d) d^t over the integers, including the boundary y=R.
    def scaled(t, x, denom):
        f, g = 1, x
        for _ in range(1, t):
            f, g = g, 2*x*g-denom*denom*f
        return g
    cases = 0
    for R, s in ((80, 1), (200, 2), (300, 3)):
        t = ceil(10*sqrt(R*s)*log(2*R))
        divisor = scaled(t, R+s, R-s) * factorial(s)
        for n in range(R+1):
            value = scaled(t, R+s-2*n, R-s) * prod(b-n for b in range(1, s+1))
            if n:
                assert abs(value) * (3 ** (20*s)) <= divisor
            else:
                assert value == divisor
            cases += 1
    print(f"Exact integer Chebyshev checks passed at {cases} points")


def topo(x):
    # Smaller independent toy instance for the fixed simplicial realization.
    # Circular generators w_1,w_2,u,z are the four ambient axes.
    ell, dim = 4, 4
    late = 16
    sources = [[1, 2, 8], [4, 1 + 8*(x & 1)], [4, 2 + 8*((x >> 1) & 1)],
               [4, 3 + 8*((x >> 2) & 1)], [12]]
    gen = {}
    simplices = {}
    cycles = {}
    count = 0

    def vertex():
        nonlocal count
        count += 1
        return count

    def add(face, birth):
        for size in range(1, len(face)+1):
            for f in combinations(sorted(face), size):
                if f in simplices:
                    g = simplices[f]
                    assert g[0] <= birth[0] and g[1] <= birth[1]
                else:
                    simplices[f] = birth

    def circle(g, j):
        b, c = vertex(), vertex()
        for edge in ((0, b), (b, c), (c, 0)):
            add(edge, g)
        cycles[g, j] = [0, b, c]

    def attach(walk, birth):
        top = [vertex() for _ in walk]
        apex = vertex()
        for i in range(len(walk)):
            a, b, c, f = walk[i-1], walk[i], top[i-1], top[i]
            assert a != b
            add((a, b, f), birth)
            add((a, c, f), birth)
            add((apex, c, f), birth)

    add((0,), (0, 0))
    for layer in range(ell, ell + 5):
        for i in range(layer + 1):
            g = i, layer-i
            gen[g] = sources[i] if layer == ell else [1 << a for a in range(dim)]
            for j in range(len(gen[g])):
                circle(g, j)
    for g, vectors in gen.items():
        for dest in ((g[0]+1, g[1]), (g[0], g[1]+1)):
            for j, c in enumerate(vectors):
                choices = [c if dest in gen else 0]
                if sum(g) == ell and g[0] in (1, 2, 3) and j == 1:
                    choices = [c & 7, c | 8]
                for target in choices:
                    walk = cycles[g, j].copy()
                    for idx in positions(target):
                        walk.extend(cycles[dest, idx])
                    grade = dest if (target == c or dest not in gen) else (
                        dest[0] + late, dest[1])
                    attach(walk, grade)
    return simplices, gen, cycles


def check_topology():
    original, _, _ = topo(0)
    changed = defaultdict(int)
    for i in range(3):
        other, _, _ = topo(1 << i)
        assert other.keys() == original.keys()
        for f in original:
            if other[f] != original[f]:
                assert original[f][0] ^ other[f][0] == 16
                assert original[f][1] == other[f][1]
                changed[f] += 1
    assert changed and all(n == 1 for n in changed.values())

    def leq(a, b):
        return a[0] <= b[0] and a[1] <= b[1]

    def bd(f):
        return combinations(f, len(f)-1)

    checks = 0
    for x in (0, 1):
        entries, gen, cycles = topo(x)
        for p in [*gen, (0, 0), (4, 5), (9, 9), (25, 9)]:
            active_faces = [f for f, b in entries.items() if leq(b, p)]
            edges = {f: j for j, f in enumerate(f for f in active_faces if len(f) == 2)}
            # Dimension from the two actual simplicial boundaries.
            b1 = rank((1 << i) ^ (1 << j) for i, j in edges)
            b2 = basis(xor_all(1 << edges[e] for e in bd(f))
                       for f in active_faces if len(f) == 3)
            assert len(edges)-b1-len(b2) == len(gen.get(p, []))
            if p in gen:
                def loop(g, j):
                    v = cycles[g, j]
                    return xor_all(1 << edges[tuple(sorted(e))] for e in combinations(v, 2))

                cols = [loop(p, j) for j in range(len(gen[p]))]
                lifted = basis([*b2.values(), *cols])
                assert len(lifted) == len(b2) + len(cols)
                for g, vectors in gen.items():
                    if g != p and leq(g, p):
                        for j, v in enumerate(vectors):
                            c = loop(g, j) ^ xor_all(cols[idx] for idx in positions(v))
                            while c:
                                c ^= b2[c.bit_length()-1]
            checks += 1
    print(f"Fixed simplicial complex with {len(original)} faces and {len(changed)} variable records")
    print(f"Actual H1 dimensions at {checks} grades and all active transitions passed")



def check_forests():
    count = 0
    for n in range(1, 8):
        # End rays off the path are also required to be in the full-tree region.
        for i, j in product(range(n+5), repeat=2):
            path = (i+j == n+2 or (i+j == n+3 and min(i,j) >= 1))
            tree = (i+j >= n+4 or (i,j) in ((0,n+3),(n+3,0)))
            assert int(path)+int(tree) == int(i+j >= n+2)
        for x in range(1 << n):
            root = "base"
            parent = {root: root, "first": "first", "last": "last"}
            parent.update({(i,j): (i,j) for i in range(n+1) for j in (0,1)})

            def find(v):
                while parent[v] != v:
                    v = parent[v]
                return v

            def connect(a,b):
                a,b = find(a),find(b)
                assert a != b
                parent[a] = b

            connect("first",(0,0))
            connect("last",(n,0))
            for i in range(n):
                for j in range(2):
                    connect((i,j),(i+1,j ^ ((x >> i) & 1)))
            even = (x.bit_count() & 1) == 0
            assert (find("first") == find("last")) == even
            connect(root,(0,0))
            connect(root,(0,1))
            assert len({find(v) for v in parent}) == 1
            for ordinary, k in product(range(2), range(1,4)):
                # Each column records the two adjacent maps into neighbouring maxima.
                letters = 2+ordinary
                P = letters**k
                mat = []
                for i in range(n+3):
                    alphabet = letters-1 if i in (0,n+2) else letters
                    for word in product(range(alphabet), repeat=k):
                        col = 0
                        for j in (i-1,i):
                            if 0 <= j <= n+1:
                                swap = (j == i-1 and 1 <= j <= n and x >> (j-1) & 1)
                                target = tuple((ordinary+1+ordinary-b)
                                               if swap and b >= ordinary else b
                                               for b in word)
                                idx = sum(b*(letters**f) for f,b in enumerate(target))
                                col ^= 1 << (P*j + idx)
                        mat.append(col)
                observed = len(mat)-rank(mat)
                assert observed == ((2**k if even else 1) if ordinary else int(even))
                count += 1
    print(f"Forest matching, corner supports and {count} full-path rank tests passed")


def check_strips():
    # Check the actual endpoint compression under independently fitted strips.
    # This is the order-one path part of the argument, before arbitrary contractions.
    b = d-1
    count = 0
    for x, y in zip(samples, reversed(samples)):
        for offset in range(b):
            def block(i):
                return (i-offset)//b
            forms = {}
            for i in range(L+3):
                number = block(i)
                if number not in forms:
                    labels = [t for t in range(m) if block(t+1) == number]
                    forms[number] = next(w for w in range(1 << r)
                                         if all(dot(w,A[t]) == ((x ^ y) >> t) & 1
                                                for t in labels))

            def shear(g, v):
                return v ^ (z if dot(forms[block(g)], v) else 0)

            mark = [i for i in range(L+3) if (i-offset) % b < 4]
            erase = xor_all(z << (i*D) for i in mark)
            left, right = [], []
            for i in range(L+2):
                for j in range(D):
                    xcol = ycol = 0
                    for target in (i, i+1):
                        xcol ^= shear(target, shear(i,1 << j)) << (D*target)
                        ycol ^= 1 << (j+D*target)
                    left.append(xcol)
                    right.append(ycol)
            for i in range(1,m+1):
                for v in (u, vals(x)[i-1]):
                    xcol = ycol = 0
                    for target in range(i,i+3):
                        xcol ^= shear(target,v) << (D*target)
                        ycol ^= shear(i,v) << (D*target)
                    left.append(xcol)
                    right.append(ycol)
            assert all(not ((f ^ g) & ~erase) for f,g in zip(left,right))
            assert abs(rank(left)-rank(right)) <= len(mark)
            count += 1
    print(f"All {count} local shear and endpoint compression comparisons passed")



def pivot5(c, pivots):
    vec = dict(c)
    while vec:
        i = min(vec)
        val = vec[i]
        if i not in pivots:
            factor = pow(val, -1, 5)
            pivots[i] = {j: (a * factor) % 5 for j, a in vec.items()}
            return True
        for j, a in pivots[i].items():
            entry = (vec.get(j, 0) - val * a) % 5
            if entry:
                vec[j] = entry
            else:
                vec.pop(j, None)
    return False


def local_types():
    # Source types 0,1, plane 2, sinks 3,4.
    lookup = {}
    for i,j in product(range(4), repeat=2):
        if i+j in (0, 6):
            continue
        lookup[i,j] = (0 if not i else 1 if not j else
                       3 if j == 3 else 4 if i == 3 else 2)
    assert len(lookup) == 14
    return lookup


def compare5(a,b,k,t):
    P = 1 << k
    if a == b:
        n = P if a == 2 else 1
        return [[int(i==j) for j in range(n)] for i in range(n)]
    if b == 2:
        return [[int(j == a*(P-1))] for j in range(P)]
    if a == 2:
        return [[pow(t if b == 4 else 1,j.bit_count(),5) for j in range(P)]]
    assert a in (0,1) and b in (3,4)
    return [[pow(t,k,5) if a == 1 and b == 4 else 1]]


def check_generalized5(typ, edges, k, t):
    # Direct section equations and dual-section equations at a line.
    if all(a == 2 for a in typ):
        return 1 << k
    offsets = [0]
    for a in typ:
        offsets.append(offsets[-1] + ((1 << k) if a == 2 else 1))
    endpoint = next(i for i,a in enumerate(typ) if a != 2)
    for dual in (False,True):
        equations = {}
        for i,j in edges:
            mat = compare5(typ[i],typ[j],k,t)
            if dual:
                i,j = j,i
                mat = list(zip(*mat))
            for r,row in enumerate(mat):
                eq = {offsets[i]+c:a for c,a in enumerate(row) if a}
                eq[offsets[j]+r] = 4
                pivot5(eq,equations)
        if not pivot5({offsets[endpoint]:1},equations):
            return 0
    return 1


def check_five():
    grades = local_types()
    all_vertices = list(grades)

    def leq(a,b):
        return a[0] <= b[0] and a[1] <= b[1]

    def matrix_product(left,right):
        return [[sum(x*y for x,y in zip(row,col)) % 5 for col in zip(*right)]
                for row in left]

    for a,b,c in product(grades,repeat=3):
        if leq(a,b) and leq(b,c):
            for k,t in product((1,2,3),(2,3)):
                assert matrix_product(compare5(grades[b],grades[c],k,t),
                                      compare5(grades[a],grades[b],k,t)) == (
                                          compare5(grades[a],grades[c],k,t))
    count = 0
    for _ in range(360):
        verts = [rng.choice(all_vertices)]
        edges = set()
        for _ in range(rng.randrange(1,10)):
            i = rng.randrange(len(verts))
            choices = [v for v in grades if leq(v,verts[i]) or leq(verts[i],v)]
            v = rng.choice(choices)
            j = len(verts)
            edges.add((i,j) if leq(verts[i],v) else (j,i))
            verts.append(v)
        for i,j in combinations(range(len(verts)), 2):
            if rng.randrange(3) == 0 and verts[i] != verts[j]:
                if leq(verts[i],verts[j]):
                    edges.add((i,j))
                if leq(verts[j],verts[i]):
                    edges.add((j,i))
        typ = [grades[v] for v in verts]
        for k in (1,2,3):
            assert check_generalized5(typ,edges,k,2) == check_generalized5(typ,edges,k,3)
            count += 1
    for k in (2,4,6,8):
        row0 = compare5(2,4,k,2)[0]
        row1 = compare5(2,4,k,3)[0]
        # T = I + u v^t with u=(e1-e0)/2 and v=row0-row1.
        v = [(x-y) % 5 for x,y in zip(row0,row1)]
        assert v[0] == v[-1] == 0
        assert (1+3*(v[1]-v[0])) % 5 != 0
        assert [(r+3*(row1[1]-row1[0])*q)%5 for r,q in zip(row1,v)] == row0
    cases = 0
    for k, s, subset in product((1,3,5,7),range(64),range(64)):
        diag = prod(pow(3 if (s >> i) & 1 else 2,k,5) for i in positions(subset))
        off = pow(2,k*subset.bit_count(),5)
        assert ((diag-off) % 5 != 0) == bool(dot(s,subset))
        cases += 1
    print(f"F5 functoriality, {count} pullback comparisons and four even-power isomorphisms passed")
    print(f"All {cases} scalar word tests at odd powers passed")


def check_table_counts():
    # Compute nonzero entries of the displayed data inclusion powers.
    for k in range(1,11):
        sparse = 0
        dense = 0
        for indices in product((0,1), repeat=k):
            sparse += 1
            dense += prod(1+i for i in indices)
        assert dense-sparse == 3**k - 2**k
    print("Variable entry counts through order ten passed")


if __name__ == "__main__":
    check_restrictions()
    check_tensors()
    check_character_queries()
    check_orbits()
    check_shifts()
    check_chebyshev()
    check_topology()
    check_forests()
    check_strips()
    check_five()
    check_table_counts()
    print("Passed finite regression checks only")
