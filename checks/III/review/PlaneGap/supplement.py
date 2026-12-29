"""Finite checks of sign propagation, sparse inverses, and the rank-six example.

Run python -B supplement.py with the standard library. No reduction code used.
"""
from collections import Counter
from itertools import permutations, product

assert __debug__, "Run without -O."


def test_signs():
    # Each bit number a in a 2^12-bit integer represents one choice of the
    # twelve D-diagonal witnesses. A set bit of a selects an a endpoint.
    full = (1 << (1 << 12))-1
    free = [sum(1 << a for a in range(1 << 12) if a & (1 << j)) for j in range(12)]
    sat = [free[i] | free[i+1] | free[i+2] for i in range(0, 12, 3)]
    passing = [full]
    for clause in sat:
        passing += [x & clause for x in passing]
    all_signs = (-3, -2, -1, 1, 2, 3)
    stats = Counter()
    for base in product(all_signs, repeat=6):
        groups = {abs(t): [] for t in base}
        choices = full
        for j, t in enumerate(base):
            for i in (j, j+6):
                left = free[i] if t > 0 else full ^ free[i]
                groups[abs(t)].append((left, full ^ left))
        for g in groups.values():
            for j, (_, right) in enumerate(g):
                next_left = g[(j+1) % len(g)][0]
                choices &= full ^ (right & next_left)
        assert choices.bit_count() == 2**len(groups)
        expected = 0
        for values in product((False, True), repeat=len(groups)):
            labeling = dict(zip(groups, values))
            code = sum(1 << j for j, t in enumerate(base+base) if labeling[abs(t)] == (t > 0))
            expected |= 1 << code
        assert choices == expected
        for keep, condition in enumerate(passing):
            stats["subsets"] += 1
            ok = bool(choices & condition)
            stats["possible"] += ok
            if keep == 15:
                stats["full SAT"] += ok
                stats["full UNSAT"] += not ok
    assert stats["full UNSAT"] == 6  # exactly the conflicting repeated units
    print("ordered two-clause signed formulas", 6**6, dict(stats))


def identity(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def inverse(a, q):
    n = len(a)
    rows = [list(r) + list(s) for r, s in zip(a, identity(n))]
    for i in range(n):
        j = next((j for j in range(i, n) if rows[j][i]), None)
        if j is None:
            return None
        rows[i], rows[j] = rows[j], rows[i]
        t = pow(rows[i][i], -1, q)
        rows[i] = [u*t % q for u in rows[i]]
        for j in range(n):
            if j != i and (v := rows[j][i]):
                rows[j] = [(x-v*y) % q for x, y in zip(rows[j], rows[i])]
    return tuple(tuple(row[n:]) for row in rows)


def test_sparse(n, q):
    # For n=3 check all matrices. For n=4 check all matrices with at most
    # two nonzeros per column. A zero column is trivially singular.
    columns = [v for v in product(range(q), repeat=n)
               if n == 3 or 1 <= sum(map(bool, v)) <= 2]
    perms = list(permutations(range(n)))
    stats = Counter()
    for cols in product(columns, repeat=n):
        a = tuple(zip(*cols))
        b = inverse(a, q)
        stats["tested"] += 1
        if b is None:
            continue
        stats["invertible"] += 1
        if any(all(a[i][j] and b[j][i] for i, j in enumerate(p)) for p in perms):
            stats["matching"] += 1
            continue
        assert n == 3
        assert max(sum(map(bool, col)) for col in cols) == 3
        assert max(sum(map(bool, col)) for col in zip(*b)) == 3
        ax = [(0, 0), (0, 2), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)]
        bx = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 1), (2, 2)]
        assert any(all(a[y[i]][x[j]] for i, j in ax)
                   and all(b[x[i]][y[j]] for i, j in bx) for x, y in product(perms, repeat=2))
        stats["three-block"] += 1
    print("sparse", n, q, dict(stats))


def matmul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b)) for row in a)


def block(a, b, c, d):
    return tuple(e+f for e, f in zip(a+c, b+d))


def subtract(a, b):
    return tuple(tuple(u-v for u, v in zip(r, s)) for r, s in zip(a, b))


def rotations(x):
    return x, x[-1:]+x[:-1], x[-2:]+x[:-2]


def test_three_parameters():
    # Check the deduction from all possible cycle marks before using the example.
    six = set()
    for length in (2, 4, 6):
        for w in product(range(3), repeat=length):
            if any(2*w.count(j) >= length for j in range(3)):
                continue
            assert length == 6
            if any(len(set((w+w)[j:j+3])) == 3 for j in range(6)):
                continue
            six.add(w)
    assert six == {(r+r)[s:s+6] for p in permutations(range(3)) for s in range(6)
                   for r in [tuple(i for i in p for _ in range(2))]}
    x = rotations((4, -2, -6)) + ((-2, -2, -2),)*2 + ((0, 0, 0),)
    y = rotations((-1, 1, -5)) + rotations((1, -3, -3))
    p = ((0, 0, 1), (1, 0, 0), (0, 1, 0))
    d = ((1, 0, 0), (0, 1, 0), (1, 1, 1))
    e = ((1, 0, 0), (0, 1, 0), (-1, -1, 1))
    zero, one = ((0, 0, 0),)*3, identity(3)
    a = block(one, e, subtract(one, p), subtract(zero, matmul(p, e)))
    b = block(p, one, matmul(d, subtract(one, p)), subtract(zero, d))
    assert matmul(a, b) == matmul(b, a) == identity(6)
    dist = {}
    for i, j in product(range(6), repeat=2):
        delta = [r-s for r, s in zip(y[i], x[j])]
        assert not a[i][j] or max(delta) <= 3
        assert not b[j][i] or min(delta) >= -3
        dist[i, j] = max(map(abs, delta))
    assert all(min(dist[i, j] for i in range(6)) >= 3 for j in range(3))
    matching_costs = Counter(max(dist[i, j] for i, j in enumerate(g)) for g in permutations(range(6)))
    assert min(matching_costs) == 5 and sum(matching_costs.values()) == 720
    print("surviving six-cycle mark words", len(six), "matching costs", dict(matching_costs))


if __name__ == "__main__":
    test_signs()
    for size, modulus in ((3, 2), (3, 3), (4, 2)):
        test_sparse(size, modulus)
    test_three_parameters()
    print("PASS")
