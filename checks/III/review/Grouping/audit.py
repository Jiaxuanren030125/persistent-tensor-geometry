"""Independent integer and finite-field checks for the Grouping audit."""

from itertools import combinations, product
from math import comb, isqrt


def next_prime(n):
    n += 1
    while any(n % d == 0 for d in range(2, isqrt(n) + 1)):
        n += 1
    return n


def rank(a, p):
    a = [row[:] for row in a]
    r = 0
    for j in range(len(a[0])):
        k = next((i for i in range(r, len(a)) if a[i][j] % p), None)
        if k is None:
            continue
        a[k], a[r] = a[r], a[k]
        pivot = [x * pow(a[r][j], -1, p) % p for x in a[r]]
        for i in range(r + 1, len(a)):
            a[i] = [(x - a[i][j] * y) % p for x, y in zip(a[i], pivot)]
        r += 1
    return r


def balanced_sets(m, k):
    h = m // 2
    mask = (1 << k) - 1
    patterns = list(range(1 << k)) * (m >> k)
    # Fill unit pairs first if the full pattern table is absent.
    extra = [x for x in range(0 if m % 2 == 0 else 1, (mask + 1) // 2)]
    extra.sort(key=lambda x: (min(x.bit_count(), k - x.bit_count()), x))
    for x in extra[:(m - len(patterns)) // 2]:
        patterns.extend([x, mask ^ x])
    if m % 2:
        patterns.append(0)
    assert len(patterns) == m
    sets = [frozenset(j for j, b in enumerate(patterns) if b >> i & 1)
            for i in range(k)]
    assert all(len(s) == h for s in sets)
    assert all(len(a & b) <= h - 2 for a, b in combinations(sets, 2))
    return sets


def exceptional_nodes(m, requested):
    t = len(requested)
    if not t:
        return list(range(1, m + 1)), 0
    private = [min(h - set().union(*(g for g in requested if g != h)))
               for h in requested]
    cores = [h - {u} for h, u in zip(requested, private)]
    ordinary = sorted(set(range(m)) - set(private),
                      key=lambda j: (j not in cores[-1], j))
    x = [0] * m
    a, b = m * m + 1, m + 1
    target = 3 * a * b ** (t - 1)
    for i, j in enumerate(ordinary, 1):
        x[j] = i + a * sum(b**r for r in range(t - 1) if j in cores[r])
    for u, c in zip(private, cores):
        x[u] = target - sum(x[j] for j in c)
    assert len(set(x)) == m and min(x) > 0
    return x, target


def check_switches():
    totals = minors = 0
    for m, k in [(8, 2), (9, 2), (12, 3), (13, 3), (20, 5)]:
        h = m // 2
        q = next_prime((3 * k + 1) * (m * m + 1) * (m + 1) ** (k - 1))
        cuts = balanced_sets(m, k)
        for t in range(k + 1):
            for req in combinations(cuts, t):
                x, target = exceptional_nodes(m, req)
                assert sum(x) < q
                g = [[pow(u, i, q) for u in x] for i in range(h - 1)]
                g.append([(u - target) * pow(u, h - 1, q) % q for u in x])
                found = set()
                for side in combinations(range(m), h):
                    exceptional = sum(x[j] for j in side) == target
                    if exceptional:
                        found.add(frozenset(side))
                    if m <= 12:
                        sub = [[row[j] for j in side] for row in g]
                        assert rank(sub, q) == h - exceptional
                        minors += 1
                totals += comb(m, h)
                assert found == set(req)
        print("Switches", (m, k), "prime", q, "patterns", 1 << k)
    print("Checked subset sums", totals, "direct maximal minors", minors)


def matmul(a, b, p):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) % p for col in cols] for row in a]


def inverse(a, p):
    n = len(a)
    b = [row + [int(i == j) for j in range(n)] for i, row in enumerate(a)]
    for j in range(n):
        i = next(i for i in range(j, n) if b[i][j])
        b[j], b[i] = b[i], b[j]
        c = pow(b[j][j], -1, p)
        b[j] = [x * c % p for x in b[j]]
        for i in range(n):
            if i != j and b[i][j]:
                b[i] = [(x - b[i][j] * y) % p for x, y in zip(b[i], b[j])]
    return [row[n:] for row in b]


def parameter(p, lam):
    # These 2p by 2p matrices act on the basis labels in F_p, not on K.
    n = 2 * p
    mat = lambda f: [[f(i, j) for j in range(n)] for i in range(n)]
    mul = lambda a, b: matmul(a, b, p)
    eye = mat(lambda i, j: int(i == j))
    a = mat(lambda i, j: int(i == ((j + 1) % p if j < p else j)))
    u = mat(lambda i, j: int(i % p == j % p) * (lam if min(i, j) >= p else 1))
    b = mul(mul(inverse(u, p), a), u)

    def comm(v, w):
        return mul(mul(mul(v, w), inverse(v, p)), inverse(w, p))

    z = comm(a, b)
    first = comm(a, comm(a, z))
    second = comm(a, comm(b, z))
    for _ in range(p - 5):
        first, second = comm(a, first), comm(a, second)
    assert first != eye
    powers = [eye]
    for _ in range(p):
        powers.append(mul(first, powers[-1]))
    assert powers[-1] == eye
    value = powers[:-1].index(second)
    assert value == (lam + 1) * pow(lam - 1, -1, p) % p
    return value


def check_parameters():
    for p in (5, 7, 11):
        values = [parameter(p, lam) for lam in range(2, p)]
        assert len(set(values)) == p - 2
        print("Labeled code parameters", p, values)


def check_invisibility():
    # Each cycle chooses a perfect matching. Both matchings retain the same
    # grouped edge table whenever neither tested edge has two outside vertices.
    m, b = 8, 4
    left = [(0, 1), (2, 3)]
    right = [(4, 5), (6, 7)]
    cycles = list(product(left, right))
    count = 0
    for size in range(1, b + 1):
        for outside in combinations(range(m), size):
            group = [i if i in outside else -1 for i in range(m)]
            touched = 0
            for (i, j), (u, v) in cycles:
                def edges(labels):
                    return sorted(tuple(sorted((group[a], group[c]))) for a, c in labels)
                x = edges([(i, u), (j, v)])
                y = edges([(i, v), (j, u)])
                touch = bool({i, j}.intersection(outside) and {u, v}.intersection(outside))
                assert (x != y) == touch
                touched += touch
                count += 1
            assert touched <= comb(size, 2)
    print("Grouped four-cycle comparisons", count)
    # At two equally weighted visible cuts use opposite one-wire blocks.
    # The actual sum is 2 sqrt(2), whose square differs from the aggregate.
    assert 4 * 2 != (1 + 2) * (2 + 1)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    check_invisibility()
    check_parameters()
    check_switches()
    print("PASS")
