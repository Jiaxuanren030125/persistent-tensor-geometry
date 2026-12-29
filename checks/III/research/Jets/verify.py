"""Finite Hasse-jet and persistence checks for Jets.tex, Python 3.9+.

Every matrix computation is in F_1009. Rank lower bounds lift to Q as
explained in the paper. No claim about asymptotic results is tested here.
"""

from itertools import combinations
from math import comb, isqrt
from operator import mul


P = 1009
DEGREE, ORDER, Q = 22, 7, 10
POINTS = [(-80, 15), (26, -22), (30, -78), (10, 1),
          (-77, -20), (12, -37), (60, -74), (-36, -64),
          (33, 22), (27, 0), (11, 33), (9, -11)]
R = len(POINTS)
D, B = comb(DEGREE + 2, 2), comb(ORDER + 1, 2)
H = Q * B - D
SITES = tuple(range(R))


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def transpose(rows):
    return list(zip(*rows))


def dot(a, b):
    return sum(map(mul, a, b)) % P


def multiply(a, b):
    cols = transpose(b)
    return [[dot(row, col) for col in cols] for row in a]


def evaluate(a, x):
    return [dot(row, x) for row in a]


def echelon(rows):
    """Forward elimination. A pivot row starts at its leading column."""
    pivots = {}
    for data in rows:
        row = list(data)
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in pivots:
                unit = pow(row[j], -1, P)
                pivots[j] = [(x * unit) % P for x in row[j:]]
                break
            scale = row[j]
            row[j:] = [(x - scale * y) % P
                       for x, y in zip(row[j:], pivots[j])]
    return pivots


def rank(rows):
    return len(echelon(rows))


def nullspace(rows):
    pivots = echelon(rows)
    n = len(rows[0])
    order = sorted(pivots, reverse=True)
    result = []
    for i in range(n):
        if i in pivots:
            continue
        x = [0] * n
        x[i] = 1
        for j in order:
            x[j] = (-dot(pivots[j][1:], x[j + 1:])) % P
        result.append(x)
    return result


def powers(bound):
    return [(i, t - i) for t in range(bound) for i in range(t + 1)]


def jet(x, y):
    return [[(comb(i, a) * comb(j, b) * pow(x, i - a, P)
              * pow(y, j - b, P)) % P if i >= a and j >= b else 0
             for i, j in powers(DEGREE + 1)]
            for a, b in powers(ORDER)]


def block(v, i):
    return v[B * i:B * (i + 1)]


def project(relations, i):
    return [block(v, i) for v in relations]


def check_configuration():
    require(all(P % t for t in range(2, isqrt(P) + 1)), "prime")
    require(len({(x % P, y % P) for x, y in POINTS}) == R, "distinct sites")
    for a, b, c in combinations(POINTS, 3):
        det = ((b[0] - a[0]) * (c[1] - a[1])
               - (c[0] - a[0]) * (b[1] - a[1]))
        require(det % P, "noncollinearity")
    print(comb(R, 3), "noncollinear triples")
    jets = [row for site in POINTS for row in jet(*site)]
    # Global relations of the transposed evaluation matrix. Restricting
    # their support gives every subset's complete relation space.
    relations = nullspace(transpose(jets))
    require(len(relations) == R * B - D, "full rank at all sites")
    require(not any(map(any, multiply(relations, jets))), "global relations")
    require(rank(relations) == len(relations), "independent basis")
    columns = transpose(relations)
    print("Global jet rank", D, "and relation dimension", len(relations))
    table = {}
    independent = set()
    projected = {}
    for s in [Q, Q + 1]:
        for labels in combinations(SITES, s):
            omitted = [i for i in SITES if i not in labels]
            coeffs = nullspace([v for i in omitted for v in block(columns, i)])
            require(len(coeffs) == s * B - D, ("spanning", labels))
            rel = multiply(coeffs, relations)
            require(all(not any(block(v, i)) for v in rel for i in omitted),
                    "support")
            table[labels] = rel
            if s == Q:
                for i in labels:
                    local = project(rel, i)
                    require(rank(local) == H, ("projection", i, labels))
                    projected[i, labels] = local
                    independent.add(tuple(j for j in labels if j != i))
    require(len(independent) == comb(R, Q - 1), "all smaller subsets")
    print(len(independent), "nine-site ranks", (Q - 1) * B)
    print(comb(R, Q), "ten-site ranks", D)
    comparisons = 0
    for i in SITES:
        others = [j for j in SITES if j != i]
        for base in combinations(others, Q - 2):
            for j, k in combinations([t for t in others if t not in base], 2):
                j1, j2 = [tuple(sorted(base + (i, u))) for u in (j, k)]
                require(rank(projected[i, j1] + projected[i, j2]) == 2 * H,
                        ("disjoint projected relations", i, j1, j2))
                comparisons += 1
    print(comparisons, "pairs of projections all have stacked rank", 2 * H)
    return jets, table


def check_projective(jets, table):
    form = [(i ** 3 + 2) % P for i in range(D)]
    values = evaluate(jets, form)
    require(all(any(block(values, i)) for i in SITES), "nonzero projective jets")
    for labels, rel in table.items():
        weights = [[dot(block(v, i), block(values, i)) for i in labels]
                   for v in rel]
        require(all(sum(row) % P == 0 for row in weights), "compatibility")
        require(rank(weights) == min(len(labels) - 1, len(rel)),
                ("projective calibration", labels))
    print("Projective compatibility ranks", H, "on all", comb(R, Q),
          "ten-site subsets and", Q, "on all", comb(R, Q + 1),
          "eleven-site subsets")


def multirank(jets, labels, left, form):
    # Matrix rows are inputs. Output blocks are in the order
    # (prefix sum + slack, full sum, terminal scalar).
    rows = []
    zeros = [0] * D
    for i in range(D):
        unit = zeros.copy()
        unit[i] = 1
        rows.append(unit + zeros + [form[i]])
    for i in labels:
        for u in block(jets, i):
            rows.append((u if i in left else zeros) + u + [dot(u, form)])
    return rank(rows)


def check_gap(jets, table):
    retained = tuple(range(Q - 1))
    labels = tuple(range(Q - 2)) + (Q - 1, Q)
    left = labels[:-1]
    k_rows = multiply(project(table[labels], labels[-1]), block(jets, labels[-1]))
    require(rank(k_rows) == H, "intersection dimension")
    invisible = nullspace([row for i in retained for row in block(jets, i)])
    delta = next(w for w in invisible if any(evaluate(k_rows, w)))
    f = [sum(col) % P for col in transpose(nullspace(k_rows))]
    g = [(x + y) % P for x, y in zip(f, delta)]
    require(not any(evaluate(k_rows, f)) and any(evaluate(k_rows, g)),
            "intersection separates")
    v, w = evaluate(jets, f), evaluate(jets, g)
    require(all(any(block(a, i)) for i in SITES for a in (v, w)), "scalar ranks")
    require(tuple(i for i in SITES if block(v, i) == block(w, i)) == retained,
            "exact agreement")
    a = multirank(jets, labels, left, f)
    b = multirank(jets, labels, left, g)
    require((a, b) == (2 * D, 2 * D + 1), "two-slice test")
    print("Example agreement on sites 1 to 9, all local ranks one, multiranks", a, b)


def check_invertible(jets, table):
    """Full-rank observations in the 12-site and 10-site examples."""
    retained = tuple(range(Q - 1))
    labels = tuple(range(Q - 2)) + (Q - 1, Q)
    pair = [Q - 3, Q - 1]  # sites 8, 10 are consecutive in labels
    k_rows = multiply([sum((block(v, i) for i in pair), []) for v in table[labels]],
                      [row for i in pair for row in block(jets, i)])
    require(rank(k_rows) == H, "partial-sum space")
    invisible = nullspace([row for i in retained for row in block(jets, i)])
    delta = next(w for w in invisible if any(evaluate(k_rows, w)))
    basis = nullspace(k_rows)
    # A deterministic stream of small residues for linear combinations.
    state = 39
    def residue():
        nonlocal state
        state = (1664525 * state + 1013904223) % (2 ** 32)
        return state % P

    f = multiply([[residue() for _ in basis] for _ in range(B)], basis)
    g = [[(x + y) % P for x, y in zip(f[0], delta)]] + f[1:]
    images = [multiply(jets, transpose(matrix)) for matrix in (f, g)]
    for image in images:
        require(all(rank(block(image, i)) == B for i in SITES), "invertible sites")
    v, w = images
    require(tuple(i for i in SITES if block(v, i) == block(w, i)) == retained,
            "matrix agreement")
    require([rank(multiply(k_rows, transpose(t))) for t in (f, g)] == [0, 1],
            "matrix separation")
    require(rank(f + g) == B + 1, "distinct terminal row spaces")
    print("Both matrices have 12 invertible blocks of size", B,
          "and agree exactly on sites 1 to 9")
    print("Ranks on the partial sum for sites 8 and 10 are 0 and 1")
    print("On the first 10 sites the matrices agree at 9 and terminal rows span", B+1)


if __name__ == "__main__":
    data = check_configuration()
    check_projective(*data)
    check_gap(*data)
    check_invertible(*data)
    print("PASS")
