"""Exact finite checks of Logic.tex section 2, standard Python 3.8+."""
from itertools import product, permutations
from random import Random
from collections import Counter


def rank(rows, p):
    pivots = {}
    for row in rows:  # sparse rows of residues, consumed
        while row:
            i = min(row)
            if i not in pivots:
                inv = pow(row[i], -1, p)
                pivots[i] = {j: v * inv % p for j, v in row.items()}
                break
            a = row[i]
            for j, v in pivots[i].items():
                z = (row.get(j, 0) - a * v) % p
                if z:
                    row[j] = z
                else:
                    row.pop(j, None)
    return len(pivots)


def dense(matrix, p):
    return rank(({j: v for j, v in enumerate(row) if v} for row in matrix), p)


def bitrank(rows, labels, p):  # rows map records to disjoint binary supports
    assert p in (2, 3)
    basis = {}
    for row in rows:
        u, v = (sum(mask for k, mask in row.items() if labels[k] == i) for i in (1, 2))
        while u | v:  # u marks +1, v marks -1
            i = (u | v).bit_length() - 1
            if v >> i:
                u, v = v, u
            if i not in basis:
                basis[i] = (u, v)
                break
            x, y = basis[i]
            if p == 2:
                u ^= x
            else:
                s, t = ~(u | v), ~(x | y)
                u, v = (u & t) | (y & s) | (v & x), (v & t) | (x & s) | (u & y)
    return len(basis)


def pencil(r, clauses):
    # Row keys (group, coordinate), values are letters. Variable i has y_i at i.
    d, eq = r + 1, []
    for i in range(1, r + 1):
        eq += [{(0, i): 1, (i, j): 2} for j in (0, i)]
    for clause in clauses:
        v = 0
        for lit in clause:
            if lit > 0:
                eq.append({(0, d): 1, (0, v): 1})
                v, d = d, d + 1
            row = {(0, d): 1, (abs(lit), v): 2}
            if lit > 0:
                row[0, v] = 1
            eq.append(row)
            v, d = d, d + 1
        eq.append({(0, v): 1})
    top = [{(0, j): 1, (i, j): 1} for i in range(1, r + 1) for j in range(d)]
    return d, (top + eq + [{}], top + eq + [{(0, 0): 1}])


def satisfies(a, clauses):
    return all(any(a[abs(j) - 1] == int(j > 0) for j in c) for c in clauses)


def check_pencils(r, clauses, p, d, pair):
    count = 0
    for coeff in product(range(p), repeat=2 * r + 1):
        g, b = coeff[1::2], coeff[2::2]
        valid = bool(coeff[0] and all(g))
        if valid:
            a = tuple(z * pow(y, -1, p) % p for y, z in zip(g, b))
            valid = all(z in (0, 1) for z in a) and satisfies(a, clauses)
        for keep in product((0, 1), repeat=r + 1):
            def score(m):
                def val(i, c):
                    return coeff[2 * i + c - 2 if i else 0]
                return rank(({i * d + j: val(i, c) for (i, j), c in row.items()
                              if keep[i] and val(i, c)} for row in m), p)
            assert score(pair[1]) - score(pair[0]) == int(valid and all(keep))
            count += 1
    return count


def pad(r, d, m, t):
    h, w = len(m), d + 6
    a = [[0] * ((r + 1) * w) for _ in range(h + 6)]
    for y, row in enumerate(m):
        for (i, j), c in row.items():
            a[y][i * w + j] = c
    for i in range(r + 1):
        k = i * w
        for s, l in product((0, 3), range(3)):
            a[h + s + l][k + d + s + l] = 1
            a[h + s + l][k + d + s + (l + 1) % 3] = 2
        for row in a:
            for j in range(k, k + d):
                row[j] += row[k + d + 3]
    for y in range(h):
        a[y] = [u + v for u, v in zip(a[y], a[h])]
    assert all(set(row[j:j+w]) == {0, 1, 2} for row in a for j in range(0, len(a[0]), w))
    assert all(set(col) == {0, 1, 2} for col in zip(*a))
    return [[c for c in row for _ in range(t)] for row in a for _ in range(t)]


def records(r, t, a, b, primes, full):
    # Y, X_i, w_i, a, b' get disjoint colours. Scan actual ternary facts,
    # including all six orders. An extension record also has all three equalities.
    h, n, w = len(a), len(a[0]), len(a[0]) // (r + 1)
    colours = [0] * h + [1 + j // w for j in range(n)] + list(range(r + 2, 2*r + 4))
    u = len(colours)
    facts = {}
    for marker, offset, mat in [(u - 2, 0, a), (u - 1, h + n, b)]:
        for i, row in enumerate(mat):
            for j, v in enumerate(row):
                if v:
                    for q in permutations((marker, offset + i, h + j)):
                        facts[q] = v
    # Copies are interchangeable even as anchors.
    anchors = range(0, h + n, t) if full else [0, h - 7*t, *range(h, h+n, w)]
    for z in [None, *anchors, *range(h + n, u)]:
        rows = []
        for i, ci in enumerate(colours):
            row = {}
            for j, cj in enumerate(colours):
                key = (ci, cj, i == j, z == i, z == j, facts.get((z, i, j), 0))
                row[key] = row.get(key, 0) | (1 << j)
            rows.append(row)
        keys = sorted(set().union(*rows))
        kind = -1 if z is None else colours[z]
        for p in primes:
            scores = []
            rng = Random(1234 + 17 * kind + p)
            trials = [(mask, None, None) for mask in range(1 << (r + 2))]
            if z == u - 2:  # all core coefficients in either orientation
                trials += [(0, flip, c) for flip in (False, True)
                           for c in product(range(p), repeat=1+2*r)]
            for mask, flip, coeff in trials:
                labels = {k: rng.randrange(p) for k in keys}
                for i in range(r + 2):  # vary every diagonal identity branch
                    off = labels[i, i, False, False, False, 0]
                    shift = rng.randrange(1, p) if mask >> i & 1 else 0
                    labels[i, i, True, False, False, 0] = (off + shift) % p
                if coeff:
                    for i in range(r+1):
                        ij = (i+1, 0) if flip else (0, i+1)
                        key = ij + (False, False, False)
                        for c in ([1, 2] if i else [1]):
                            labels[key + (c,)] = (labels[key + (0,)] +
                                                coeff[2*i+c-2 if i else 0]) % p
                scores.append(bitrank(rows, labels, p))
            yield (kind, p), (keys, scores)


def border_check():
    # Equal rank profiles for C+dJ should determine all tested border ranks.
    checks = 0
    for p, m in ((2, 2), (3, 1)):
        profiles = {}
        for a, b, c, d, e, f in product(range(p), repeat=6):
            core = [[a, b, c], [b, d, e], [c, e, f]]
            profile = tuple(dense([[(x+s) % p for x in row] for row in core], p)
                            for s in range(p))
            ranks = []
            for t in product(range(p), repeat=m*m+2*m):
                u, v = t[m*m:m*m+m], t[m*m+m:]
                mat = [list(t[m*i:m*i+m]) + [u[i]]*3 for i in range(m)]
                mat += [list(v) + row for row in core]
                ranks.append(dense(mat, p))
                checks += 1
            assert profiles.setdefault(profile, ranks) == ranks
    return checks


def run():
    counts = Counter()
    for p in (2, 3):
        rng = Random(p)
        for _ in range(30):
            a = [[rng.randrange(p) for _ in range(17)] for _ in range(15)]
            rows = [{v: sum(1 << j for j, c in enumerate(row) if c == v)
                     for v in range(p)} for row in a]
            assert bitrank(rows, range(p), p) == dense(a, p)
    cube = list(product(*[(i, -i) for i in (1, 2, 3)]))
    tests = [(1, []), (1, [(1, 1, 1)]), (1, [(-1, -1, -1)]),
             (1, [(1, 1, 1), (-1, -1, -1)]), (2, [(1, -2, 1), (-1, 2, -2)]),
             (2, [(1, 1, 1), (-1, -1, -1), (2, -2, -2)]), (3, cube[:-1]), (3, cube)]
    for r, clauses in tests:
        d, pair = pencil(r, clauses)
        for p in (2, 3, 5)[:4-r]:
            counts['pencils'] += check_pencils(r, clauses, p, d, pair)
        if r > 2 or not clauses:
            continue
        for t, primes in ([(2, [2]), (3, [3]), (6, [2, 3])] if r == 1 else [(2, [2])]):
            a0, a1 = (pad(r, d, m, t) for m in pair)
            w = (d + 6) * t
            b = [[1 if j // w == i else 2 if j // w == i+1 else 0
                  for j in range(len(a0[0]))] for i in range(r)]
            assert dense(a0, 3) == dense(a1, 3) and dense(a0+b, 3) == dense(a1+b, 3)
            h = len(pair[0])
            # ONE shear on the target. Use the same representative in every copy.
            wt = [(sum(a0[i*t][j] for i in (0, 1, r*d, r*d+1)) - a0[h*t][j]) % 3
                  for j in range(len(a0[0]))]
            assert wt == [int(j < t) for j in range(len(wt))]
            assert all(a1[i][j] - x == int(i//t == h-1) * wt[j]
                       for i, row in enumerate(a0) for j, x in enumerate(row))
            counts['isomorphisms'] += 1
            for p, assignment in product(primes, product((0, 1), repeat=r)):
                def probe(a):
                    return dense([[c if c != 2 else (assignment[j//w-1] if j >= w else 0)
                                   for j, c in enumerate(row)] for row in a], p)
                assert probe(a1) - probe(a0) == int(satisfies(assignment, clauses))
                counts['padded probes'] += 1
            if not any(satisfies(x, clauses) for x in product((0, 1), repeat=r)):
                ref = {}
                for a in (a0, a1):
                    for k, fingerprint in records(r, t, a, b, primes, r == 1 and t < 6):
                        assert ref.setdefault(k, fingerprint) == fingerprint
                        counts['record matrices'] += len(fingerprint[1])
                if t < 6:
                    q = 5 - t  # Deliberately use a prime not dividing t
                    def hist(a):
                        def test(row):
                            v = [int(c == 1) for c in row[:w]]
                            block = [[int(i == j) for j in range(w)] + [v[i]] for i in range(w)]
                            return dense(block + [v + [t % q]], q) == w
                        return sum(test(row) for row in a)
                    assert hist(a0) - hist(a1) == t
                    counts['negative controls'] += 1
    counts['border matrices'] = border_check()
    print("PASS", dict(counts))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
