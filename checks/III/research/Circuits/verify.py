"""Finite checks for Circuits.tex. Python 3.10 or later, standard library."""
from collections import Counter, defaultdict
from itertools import permutations, product
from math import prod


def bitstrings(k):
    return product((0, 1), repeat=k)


def support(size, edges):
    return [tuple(i for i, e in enumerate(edges) if v in e) for v in range(size)]


def graph_core(size, edges, pad=(), k=1):
    """Root 0, then k bits per edge, then one bit per local word."""
    slots = support(size, edges * k)
    words = [(v, b) for v, block in enumerate(slots) for b in bitstrings(len(block))]
    y = {w: i for i, w in enumerate(words, 1 + k*len(edges))}
    paths = []
    for w in words:
        v, b = w
        paths.append((0, y[w], 3, ("odd", w)))
        for i, e in enumerate(slots[v]):
            paths.append((0, y[w], 2, ("even", w) if i == 0 else None))
            paths.append((y[w], e + 1, 3 - b[i], None))
    count = k*len(edges) + len(words)
    for copies in pad:
        count += 1
        paths += [(0, count, 2, None)] * copies
        paths += [(count, y[words[0]], length, None) for length in (2, 3)]
    return slots, words, y, count, paths


def check_core(size, edges, pad=(), k=1):
    slots, words, y, count, paths = graph_core(size, edges, pad, k)
    best = sum(length % 2 for _, _, length, _ in paths) - size
    maximum_words = Counter()
    extensions = 0
    for bits in bitstrings(count):
        assigned = (0,) + bits
        desired = tuple((v, tuple(bits[i] for i in block)) for v, block in enumerate(slots))
        score = sum(assigned[y[v, b]] * (1 - 2 * sum(s != t for s, t in zip(b, desired[v][1])))
                    for v, b in words)
        failed = [(length, tag) for i, j, length, tag in paths
                  if (assigned[i] ^ assigned[j]) != length % 2]
        overshoot = sum(b * assigned[count - len(pad) + i + 1] for i, b in enumerate(pad))
        assert len(failed) == best + size - score + overshoot
        assert len(failed) >= best
        if len(failed) == best:
            chosen = tuple(t[1] for _, t in failed if t and t[0] == "even")
            assert chosen == desired
            maximum_words[chosen] += 1
            extensions += prod(length for length, _ in failed)
    assert len(maximum_words) == 2 ** (k*len(edges))
    assert set(maximum_words.values()) == {1}
    return best, maximum_words, extensions


def verify_all_subdivided_cuts():
    """Exhaust every actual cut by Gray code, with no path-optimality assumption."""
    edges = [(0, 1)]
    tau, expected, expected_count = check_core(2, edges)
    _, _, _, u, paths = graph_core(2, edges)
    incidences = [0] * (1 + u)
    prefixes = 0
    final = defaultdict(list)
    m = 0
    for a, b, length, tag in paths:
        for j in range(length):
            end = j + 1 == length
            if end:
                c = b
                if tag:
                    final[tag[0]].append((1 << m, tag[1]))
            else:
                c = len(incidences)
                incidences.append(0)
                prefixes |= 1 << m
            incidences[a] ^= 1 << m
            incidences[c] ^= 1 << m
            a, m = c, m + 1
    d = len(incidences) - 1
    assert (m, d, tau) == (30, 23, 4)
    masks = (1 << m) - 1
    count = 0
    direct, dual = Counter(), Counter()
    mask = 0
    top = m - tau
    base = 1 << (d + 1)
    integer_answer = 0
    for i in range(1 << d):
        if i:
            mask ^= incidences[(i & -i).bit_length()]
        crossing = mask.bit_count()
        assert crossing <= top
        count += crossing == top
        if mask & prefixes != prefixes:
            continue
        integer_answer += base ** (m - crossing)
        if crossing == top:
            direct[tuple(w for e, w in final["even"] if (mask ^ masks) & e)] += 1
            dual[tuple(w for e, w in final["odd"] if mask & e)] += 1
    assert count == expected_count
    assert direct == dual == expected
    assert integer_answer // (base ** tau) % base == len(expected)
    print("All", 2**d, "cuts of the 30-edge graph checked,", count, "maxima,", len(direct),
          "canonical states.")


def check_triangle():
    _, tensor, _ = check_core(3, [(0, 1), (1, 2), (2, 0)])
    # Slots in sorted edge order are (j,i), (j,k), (k,i).
    x = ((7, 11), (3, 9))
    y = ((10, 0), (2, 1))
    z = Counter()
    for ((_, (j, i)), (_, (j2, k)), (_, (k2, i2))), coeff in tensor.items():
        assert (j, k, i) == (j2, k2, i2)
        z[i, k] += coeff * x[i][j] * y[j][k]
    for i, k in bitstrings(2):
        assert z[i, k] == sum(x[i][j] * y[j][k] for j in range(2))
    print("Triangle contraction checked on all 32768 core assignments.")


def check_grid(n, q):
    """Test local constraints before identifying row and column labels."""
    indexes = {}
    for t in range(n):
        for i in range(n):
            if i + 1 < n:
                indexes["h", t, i] = len(indexes)
            if t + 1 < n:
                indexes["v", t, i] = len(indexes)
    constraints = []
    for t in range(n):
        for i in range(n):
            h = (indexes["h", t, max(0, i - 1)], indexes["h", t, min(i, n - 2)])
            v = (indexes["v", max(0, t - 1), i], indexes["v", min(t, n - 2), i])
            constraints.append((h, v, t, i))
    perm, hc = Counter(), Counter()
    for labels in product(range(q), repeat=len(indexes)):
        diag = []
        adj = []
        for (a, b), (c, d), t, i in constraints:
            u, v = labels[a], labels[c]
            if u >= n or v >= n or u != labels[b] or v != labels[d] or (u == v) != (t == i):
                break
            if t == i:
                diag.append((t, u))
            if i == (t + 1) % n:
                adj.append((u, v))
        else:
            perm[tuple(diag)] += 1
            if diag[0][1] == 0:
                hc[tuple(sorted(adj))] += 1
    orders = tuple(permutations(range(n)))
    assert perm == Counter(tuple(enumerate(p)) for p in orders)
    assert hc == Counter(tuple(sorted(zip(p, p[1:] + p[:1]))) for p in orders if p[0] == 0)
    print(n, "by", n, "grid checked over", q ** len(indexes), "edge labellings.")


def grades(forms, dimension):
    """Three-layer integer lattice assigned using the rules of Proposition 3.1."""
    m = len(forms)
    bottom = (0, 0)
    result = {}
    rows = []
    for i, f in enumerate(forms):
        for bit in (0, 1):
            rows.append(((i, m - 1 - i), f, bit))
    rows.extend(((i, m - i), None, None) for i in range(m + 1))
    for x, y, z in product(range(2*dimension + 1), range(2*len(rows)-1), range(3)):
        grade = (m, m)
        if z == 0 and x % 2 == 0:
            grade = bottom
        if z > 0 and y % 2 == 0:
            g, f, bit = rows[y // 2]
            if z == 2 or (x % 2 == 0 and (f is None or (f >> (x // 2)) & 1 == bit)):
                grade = g
        result[x, y, z] = grade
    return result


def lattice_checks(edges):
    m, dimension = len(edges), 4
    forms = [(1 << i | 1 << j) & ~1 for i, j in edges]
    filtration = grades(forms, dimension)
    signature = {}
    for a, b in product(range(m+1), repeat=2):
        active = {p for p, (i, j) in filtration.items() if i <= a and j <= b}
        links = 0
        component = {}
        sizes = []
        for start in active:
            if start in component:
                continue
            component[start] = len(sizes)
            stack = [start]
            size = 0
            while stack:
                x, y, z = stack.pop()
                size += 1
                for p in ((x+1,y,z), (x-1,y,z), (x,y+1,z), (x,y-1,z), (x,y,z+1), (x,y,z-1)):
                    if p in active:
                        links += 1
                        if p not in component:
                            component[p] = len(sizes)
                            stack.append(p)
            sizes.append(size)
        at_base = [component[2*i, 0, 0] for i in range(1 + dimension)]
        assert set(at_base) == set(range(len(sizes)))
        if a + b == m - 1:
            actual = sum(1 << i for i, c in enumerate(at_base) if c != at_base[0])
            assert actual == forms[a]
        elif a + b < m - 1:
            assert len(sizes) == dimension + 1
        else:
            assert len(sizes) == 1
        b1 = links // 2 - len(active) + len(sizes)
        signature[a, b] = (tuple(sorted(sizes)), b1)
    cuts = {tuple((x & f).bit_count() % 2 for f in forms) for x in range(0, 1 << (dimension + 1), 2)}
    assert len(cuts) == 2 ** dimension
    return (Counter(filtration.values()), signature), cuts


def check_lattices():
    a = [(0, 1), (0, 4), (1, 2), (2, 3), (3, 4), (1, 3)]
    b = [(0, 1), (0, 4), (1, 2), (2, 4), (3, 1), (3, 4)]
    sa, ca = lattice_checks(a)
    sb, cb = lattice_checks(b)
    assert sa == sb and ca != cb
    assert max(map(sum, ca)) == 5
    assert {a[w.index(0)] for w in ca if sum(w) == 5} == {(1, 2), (2, 3)}
    assert max(map(sum, cb)) == 6
    print("Two 999-site lattices checked at every grid point, same signatures and different words.")


def check_paired_clones(n):
    p = n // 2
    edges = [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (4, 1)]
    words = Counter()
    for bits in bitstrings(n-1):
        z = (0,) + bits
        if sum(z) * (n - sum(z)) != n*n//4:
            continue
        if any(z[i] == z[p+i] for i in range(p)) or any(z[5:p]) or any(z[2*p:]):
            continue
        words[tuple(z[i] ^ z[j] for i, j in edges)] += 1
    expected = Counter(tuple(z[i] ^ z[j] for i, j in edges)
                       for z in [(0,) + t for t in bitstrings(4)])
    assert words == expected


def check_wheel(tour, k):
    """Each step is an oriented edge, keyed by its index in one Euler tour."""
    q = len(tour)
    assert all(tour[i][1] == tour[(i+1) % q][0] for i in range(q))
    blocks = defaultdict(list)
    for j, (_, v) in enumerate(tour * k):
        blocks[v].append(j)
    decode = {v: {} for v in blocks}
    seen = set()
    for bits in bitstrings(q*k):
        observed = tuple((b, b ^ bits[(j+1) % len(bits)]) for j, b in enumerate(bits))
        globally = []
        for v, visits in blocks.items():
            pattern = tuple(observed[j] for j in visits)
            result = {}
            for j, (a, delta) in zip(visits, pattern):
                result[j] = a
                result[(j+1) % len(bits)] = a ^ delta
            expected = {i: b for i, b in enumerate(bits) if v in tour[i % q]}
            assert expected == result
            w = tuple(sorted(result.items()))
            assert decode[v].setdefault(pattern, w) == w
            globally.append(pattern)
        seen.add(tuple(globally))
    for v, visits in blocks.items():
        assert len(set(decode[v].values())) == len(decode[v]) == 4 ** len(visits)
    assert len(seen) == 2 ** (q*k)


def check_power(p, exponent, n=8):
    def mul(x, y):
        return [sum(x[i] * y[k-i] for i in range(k+1)) % p for k in range(n+1)]

    def power(x):
        z = [1] + [0] * n
        for _ in range(exponent):
            z = mul(z, x)
        return z

    target = [1, 1] + [0] * (n-1)
    root = [1] + [0] * n
    for j in range(1, n+1):
        root[j] = (target[j] - power(root)[j]) * pow(exponent, -1, p) % p
    assert power(root) == target


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization so that assertions are active.")
    verify_all_subdivided_cuts()
    check_core(2, [(0, 1)], k=2)
    check_core(3, [(0,1), (1,2)], (1, 3))
    check_triangle()
    check_grid(2, 4)
    check_grid(3, 3)
    check_lattices()
    check_paired_clones(12)
    check_paired_clones(13)
    check_wheel([(0, 1), (1, 2), (2, 0)], 3)
    check_wheel([(0, 1), (1, 2), (2, 1), (1, 3), (3, 1), (1, 0)], 2)
    print("Wheel checked on a triangle and a doubled three-leaf tree.")
    for char, r in [(2, 1), (2, 3), (2, 7), (3, 2), (3, 8), (5, 4), (5, 24), (7, 6)]:
        check_power(char, r)
    print("Padding, balanced lifting in both parities and truncated powers passed.")
    print("Finite verification only. No asymptotic arithmetic lower bound is tested.")

