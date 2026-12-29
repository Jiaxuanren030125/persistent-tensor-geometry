"""Independent integer check of maps on endpoint cells in selected examples.

This does not invoke Lean or its geometric lemmas. The cell decomposition
uses the pulling-back of every endpoint along both translations, so
membership at p, p+t and p+2t is constant on each half-open cell.
"""
from __future__ import annotations

from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent


def indicator(corners, p, delay, hook):
    """The coordinates alive at p + delay."""
    q = tuple(x + delay for x in p)
    return {
        i for i, (birth, death) in enumerate(corners)
        if all(a <= x for a, x in zip(birth, q))
        and (any if hook else all)(x < b for b, x in zip(death, q))
    }


def matrix(m, n):
    return [[0 for _ in range(n)] for _ in range(m)]


def coefficient_maps(P):
    m, n = len(P), len(P[0])
    F = [[int(x != 0) for x in row] for row in P]
    G = [[P[i][j] for i in range(m)] for j in range(n)]
    return F, G


def boxes(positions, sides):
    def make(s):
        birth = (s, -s) + (0,) * (len(sides) - 2)
        return birth, tuple(x + l for x, l in zip(birth, sides))

    return [make(s) for s in positions]


def sparse(coefficients):
    return [[(j, c) for j, c in enumerate(row) if c] for row in coefficients]


def check_return(tag, p, F, G, start, halfway, end, modulus):
    for i in start:
        row = {}
        for j, f in F[i]:
            if j in halfway:
                for k, g in G[j]:
                    if k in end:
                        row[k] = row.get(k, 0) + f * g
        if modulus:
            row = {k: v % modulus for k, v in row.items()}
        row = {k: v for k, v in row.items() if v}
        wanted = {i: 1} if i in end else {}
        if row != wanted:
            raise ValueError(("return", tag, p, i, row, wanted))


def check_natural(tag, p, q, F, u0, u1, v0, v1):
    for i in u0:
        for j, c in F[i]:
            if j in v1 and (i not in u1 or j not in v0):
                raise ValueError(("naturality", tag, p, q, i, j, c))


def check(tag, U, V, delay, F, G, *, hook=False, modulus=0):
    axes = []
    for d in range(len(U[0][0])):
        cuts = {corner[d] - s * delay
                for box in U + V for corner in box for s in range(3)}
        axes.append(sorted(cuts | {min(cuts) - 1}))
    F, G = sparse(F), sparse(G)
    count = 0
    squares = 0
    for index in product(*(range(len(a)) for a in axes)):
        p = tuple(a[i] for i, a in zip(index, axes))
        u0, u1, u2 = (indicator(U, p, delay * s, hook) for s in range(3))
        v0, v1, v2 = (indicator(V, p, delay * s, hook) for s in range(3))
        check_return(tag, p, F, G, u0, v1, u2, modulus)
        check_return(tag, p, G, F, v0, u1, v2, modulus)
        count += 1
        for k, i in enumerate(index):
            if i + 1 == len(axes[k]):
                continue
            q = p[:k] + (axes[k][i + 1],) + p[k + 1:]
            if u0:
                check_natural(tag, p, q, F, u0, indicator(U, q, 0, hook),
                              v1, indicator(V, q, delay, hook))
            if v0:
                check_natural(tag, p, q, G, v0, indicator(V, q, 0, hook),
                              u1, indicator(U, q, delay, hook))
            squares += 2
    return f"{tag} passed, {count} cells, {squares} adjacent naturality squares, {2*count} returns"


def path_case(m):
    left = list(range(0, 4*m+1, 2)) + list(range(1, 2*m, 2))
    right = [3] + list(range(2, 4*m+1, 2)) + list(range(2*m+1, 4*m, 2))
    P = matrix(3*m+1, 3*m+1)
    for i in range(2*m+1):
        P[i][i] = 1
    for k in range(m):
        u = 2*m+1+k
        P[u][k] += 1
        P[k+m][u] += 1
        for j in range(k, k+m+1):
            P[j][j] -= 1
            if j < k+m:
                P[j][j+1] += 1
    sides = (5, 5, 2*m)
    return check(f"Three dimensions m={m}", boxes(left, sides), boxes(right, sides),
                 2, *coefficient_maps(P))


def main():
    P = [[1, 0, 0], [1, 0, 0], [-1, 1, 1]]
    lines = [check("Plane", boxes([-2, -1, 2], (5, 5)), boxes([0, 2, 3], (5, 5)),
                   2, *coefficient_maps(P))]
    lines.append(check("Plane over F2", boxes([-1, 0, 1], (3, 3)), boxes([0], (3, 3)),
                       1, *coefficient_maps([[1], [1], [1]]), modulus=2))
    for m in (3, 4, 7):
        lines.append(path_case(m))
    I = [((0, 1), (10, 11)), ((0, -1), (12, 11)), ((2, 1), (10, 9))]
    J = [((1, 0), (11, 10)), ((1, 0), (9, 12)), ((-1, 2), (11, 10))]
    F = [[1, 1, 1], [1, 1, 0], [1, 0, 1]]
    G = [[-1, 1, 1], [1, 0, -1], [1, -1, 0]]
    lines.append(check("Planar sharpness hooks", I, J, 1, F, G, hook=True))
    output = "\n".join(lines) + "\n"
    (HERE / "build").mkdir(exist_ok=True)
    (HERE / "build" / "cells.log").write_text(output, encoding="utf-8")
    print(output, end="")


if __name__ == "__main__":
    main()