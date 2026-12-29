"""Independent finite tests by rank-projective covers over prime fields.

Uses only the Python standard library. No diagonal quotient, incidence algebra,
Möbius inversion, or prior rank-size formulas are used to compute either
resolution. Run python check.py from this directory.
"""
from itertools import product
from math import comb
from random import Random

INF = (10**6, 10**6)


def below(a, b):
    return a[0] <= b[0] and a[1] <= b[1]


def product_map(cols, x, rows, p):
    y = [0] * rows
    for v, c in zip(cols, x, strict=True):
        if c:
            for i, t in enumerate(v):
                y[i] += c * t
    return tuple(val % p for val in y)


def insert(basis, vector, p, aux=()):
    """Reduce a column, recording an optional combination of columns."""
    v = vector
    w = aux
    for i in range(len(vector)):
        c = v[i]
        if not c:
            continue
        if i in basis:
            u, z = basis[i]
            v = tuple((x - c * y) % p for x, y in zip(v, u, strict=True))
            w = tuple((x - c * y) % p for x, y in zip(w, z, strict=True))
        else:
            t = pow(c, -1, p)
            basis[i] = (tuple(x * t % p for x in v), tuple(x * t % p for x in w))
            return None
    return w


def unit(n, i):
    return tuple(int(j == i) for j in range(n))


def ker(cols, p):
    basis = {}
    out = {}
    for i, v in enumerate(cols):
        rel = insert(basis, v, p, unit(len(cols), i))
        if rel is not None:
            out[i] = rel
    return out


class Module:
    def __init__(self, pts, prime):
        self.pts = pts
        self.p = prime
        self.dim = {}
        self.maps = {}

    def carry(self, a, b, x):
        return product_map(self.maps[a, b], x, self.dim[b], self.p)


def presentation(s, t, cols, p):
    pts = tuple(product(*(sorted(set(v)) for v in zip(*(s + t), strict=True))))
    x = Module(pts, p)
    reps = {}
    basis = {}
    g = len(s)
    for a in pts:
        basis[a] = {}
        for b, v in zip(t, cols, strict=True):
            assert all(not c or below(s[i], b) for i, c in enumerate(v))
            if below(b, a):
                insert(basis[a], v, p)
        reps[a] = tuple(i for i in range(g) if below(s[i], a) and i not in basis[a])
        x.dim[a] = len(reps[a])
    for a in pts:
        for b in pts:
            if below(a, b):
                matrix = []
                for i in reps[a]:
                    v = unit(g, i)
                    for j in sorted(basis[b]):
                        if v[j]:
                            u, _ = basis[b][j]
                            v = tuple((w - v[j] * z) % p for w, z in zip(v, u, strict=True))
                    matrix.append(tuple(v[k] for k in reps[b]))
                x.maps[a, b] = tuple(matrix)
    return x


def resolution(x, rank_exact=True):
    result = []
    while any(x.dim.values()):
        assert len(result) < 5, result
        # Process the hook test objects in a linear extension of the pair poset.
        # Each test kernel gets generators extending earlier hook images.
        hooks = []
        for a in x.pts:
            if not x.dim[a]:
                continue
            ends = x.pts + (INF,) if rank_exact else (INF,)
            for b in ends:
                if not below(a, b) or a == b:
                    continue
                if b == INF:
                    test = [unit(x.dim[a], i) for i in range(x.dim[a])]
                else:
                    test = list(ker(x.maps[a, b], x.p).values())
                basis = {}
                for u, v, w in hooks:
                    if below(u, a) and below(v, b) and not below(v, a):
                        z = x.carry(u, a, w)
                        if b != INF:
                            assert not any(x.carry(a, b, z))
                        insert(basis, z, x.p)
                for w in test:
                    if insert(basis, w, x.p) is None:
                        hooks.append((a, b, w))
                assert len(basis) == len(test)
        result.append(len(hooks))
        # The free coordinates in an echelon kernel give a retraction.
        y = Module(x.pts, x.p)
        lifts = {}
        free = {}
        for a in x.pts:
            labels = [k for k, (u, v, _) in enumerate(hooks)
                      if below(u, a) and not below(v, a)]
            columns = [x.carry(hooks[k][0], a, hooks[k][2]) for k in labels]
            null = ker(columns, x.p)
            assert len(labels) - len(null) == x.dim[a]
            free[a] = [labels[k] for k in null]
            lifts[a] = [dict(zip(labels, v, strict=True)) for v in null.values()]
            y.dim[a] = len(null)
        for a in x.pts:
            for b in x.pts:
                if below(a, b):
                    y.maps[a, b] = tuple(tuple(v.get(k, 0) for k in free[b])
                                         for v in lifts[a])
        x = y
    return tuple(result)


def bound(b):
    n, odd = divmod(b, 2)
    return 2 if b == 2 else n + 4 * comb(n + 1, 3) + odd * (2 * n + 1)


def separated(g, r, cols, p):
    s = [(i, g + 1 - i) for i in range(1, g + 1)]
    t = [(2 * g + j, 2 * g + r + 1 - j) for j in range(1, r + 1)]
    return presentation(s, t, cols, p)


def main():
    p = 17
    for r in range(1, 6):
        for g in (r, r + 1):
            cols = [tuple(pow(x - y, -1, p) for x in range(g))
                    for y in range(g, g + r)]
            x = separated(g, r, cols, p)
            ordinary = resolution(x, False)
            rank = resolution(x)
            assert ordinary == (g, r)
            expected = g + 4 * comb(r + 1, 3) + (0 if g == r else 2 * r)
            assert sum(rank) == expected, (ordinary, rank)
            print(f'F_{p} Cauchy {g} by {r}: ordinary {ordinary}, rank {rank}, total {sum(rank)}')
    n = 3
    sizes = []
    for cols in product(product(range(2), repeat=n), repeat=n):
        if not ker(cols, 2):
            rank = resolution(separated(n, n, cols, 2))
            assert sum(rank) <= bound(2 * n)
            sizes.append(sum(rank))
    assert len(sizes) == 168
    print('GL(3,2) cases, min, max:', len(sizes), min(sizes), max(sizes))
    rng = Random(220800300)
    pts = tuple(product(range(3), repeat=2))
    for _ in range(600):
        p = rng.choice((2, 3, 5))
        s = rng.choices(pts, k=rng.randrange(1, 7))
        t = rng.choices(pts, k=rng.randrange(0, 8))
        cols = [tuple(rng.randrange(p) if below(a, b) else 0 for a in s) for b in t]
        x = presentation(s, t, cols, p)
        ordinary = resolution(x, False)
        rank = resolution(x)
        assert len(rank) <= 3 and len(ordinary) <= 3
        assert sum(rank) <= bound(sum(ordinary)), (s, t, cols, p, ordinary, rank)
    print('Passed 600 additional seeded presentations on the 3 by 3 grid.')


if __name__ == '__main__':
    main()
