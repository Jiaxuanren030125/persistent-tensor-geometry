"""Exact stress tests for the planar model on one order-three inverse pair."""

from fractions import Fraction as F
from itertools import combinations, permutations, product


# Bjerkevik and Botnan's order-three example. Columns index sources.
A = ((1, 1, 1), (1, 0, 1), (1, 1, 0))
B = ((-1, 1, 1), (1, -1, 0), (1, 0, -1))
L, R, V = range(3), range(3, 6), range(6)
for M, N in ((A, B), (B, A)):
    for i, j in product(L, repeat=2):
        assert sum(M[i][k] * N[k][j] for k in L) == int(i == j)

C = 3
d = [[0 if i == j else C for j in V] for i in V]
for i, j in product(L, R):
    if A[j - 3][i]:
        d[i][j] = 1
    if B[i][j - 3]:
        d[j][i] = 1
for k, i, j in product(V, repeat=3):
    d[i][j] = min(d[i][j], d[i][k] + d[k][j])
for i, j in product(V, repeat=2):
    assert d[i][j] == max(d[z][j] - d[z][i] for z in V)

q = [F(i + 1, 4 * len(V)) for i in V]
scale = F(1, 64 * len(V) ** 2 * (C + 1))
probe = [(x * x - x, x * x + x) for x in q]


def normal(i, point):
    x, y = point
    return (F(1, 2) + q[i]) * x + (F(1, 2) - q[i]) * y


def restriction(origin, direction):
    """Weighted lower-entry and upper-exit values before truncating empty slices."""
    unit = min(direction) / scale
    cap = unit * min((2 - x) / v for x, v in zip(origin, direction))
    start = max((-1 - x) / v for x, v in zip(origin, direction))
    births = []
    for vertex in V:
        times = [(scale * d[i][vertex] - q[i] ** 2 - normal(i, origin))
                 / normal(i, direction) for i in V]
        births.append(unit * max(start, max(times)))
    for i, j in product(V, repeat=2):
        assert births[j] - births[i] <= d[i][j]
    return births, cap


lines = [(p, (F(1), F(1))) for p in probe]
lines.extend([((F(0), F(0)), (F(1), F(3))),
              ((F(1), F(-1)), (F(2), F(5))),
              ((F(6), F(-6)), (F(3), F(2)))])
slices = [restriction(*line) for line in lines]
for i, (beta, cap) in enumerate(slices[:len(V)]):
    assert beta == d[i] and cap > max(beta) + 2 * C
    for j in V:
        assert normal(j, probe[i]) + q[j] ** 2 == (q[i] - q[j]) ** 2
assert all(b > slices[-1][1] for b in slices[-1][0])


def cost(rows):
    """Use the same permutation on every line, even when some slices are empty."""
    return min(max(abs(row[i] - row[p[i]]) for row in rows for i in L)
               for p in permutations(R))


assert cost(d) == C
assert [ids for ids in combinations(V, 4) if cost([d[i] for i in ids]) == C] == [(1, 2, 4, 5)]
assert max(min(max(d[i][j], d[j][i]) for j in (R if i in L else L)) for i in V) == 1
profile = []
for k in range(1, len(slices) + 1):
    worst = max(cost(rows) for rows in combinations([b for b, _ in slices], k))
    assert worst <= max(1, k - 1)
    profile.append(str(worst))
print("PASS. Exact probes, common clipping, an empty restriction and 511 line subsets.")
print("Worst simultaneous cost on weighted lower-entry vectors by subset size",
      ", ".join(profile))
