"""Compressed F2 comparison for samples of equal shape, using the radical criterion."""

from functools import lru_cache


def eliminate(rows):
    pivots = {}
    for r in rows:
        while r:
            i = r.bit_length() - 1
            if i not in pivots:
                pivots[i] = r
                break
            r ^= pivots[i]
    return pivots


def nullspace(rows, size):
    pivots = eliminate(rows)
    ordered = sorted(pivots.items())
    basis = []
    for i in range(size):
        if i not in pivots:
            x = 1 << i
            for j, r in ordered:
                if (r & x).bit_count() % 2:
                    x |= 1 << j
            basis.append(x)
    return basis


def corners(X, Y):
    """Compute semisimple corner dimensions by products of packed Hom bases.

    X,Y are F2 samples with equal vertex dimensions and equal sets of nonzero
    labelled arrows. Identical isolated vertices cancel before this test.
    """
    active = sorted({v for edge in X.arrows for v in edge})
    offsets = {}
    width = 0
    for v in active:
        offsets[v] = width
        width += X.dims[v]**2

    def equations(src, dst):
        for (u, v), A in src.arrows.items():
            m, n = X.dims[u], X.dims[v]
            for i, row in enumerate(dst.arrows[u, v]):
                for j, col in enumerate(zip(*A)):
                    # The equation P_v A - B P_u = 0 at (i,j) in characteristic two.
                    yield (sum(x << (offsets[v] + i * n + k) for k, x in enumerate(col))
                           ^ sum(x << (offsets[u] + k * m + j) for k, x in enumerate(row)))

    @lru_cache(maxsize=4096)
    def mul(x, y):
        out = 0
        for v in active:
            n, a = X.dims[v], offsets[v]
            mask = (1 << n) - 1
            for i in range(a, a + n * n, n):
                row = (x >> i) & mask
                while row:
                    k = row.bit_length() - 1
                    out ^= ((y >> (a + n * k)) & mask) << i
                    row ^= 1 << k
        return out

    # E_ij = Hom(objects[j], objects[i]) inside End(X + Y).
    E = {(i, j): nullspace(equations(src, dst), width)
         for i, dst in enumerate((X, Y)) for j, src in enumerate((X, Y))}

    def diagonal_relations():
        # Off-diagonal elements are already commutators with a projection.
        # For the diagonal part of [E,E] + span{x^2 - x}, include the two
        # internal blocks and the linked commutators between opposite corners.
        for i in (0, 1):
            basis = E[i, i]
            for k, x in enumerate(basis):
                yield (mul(x, x) ^ x) << (width * i)
                for y in basis[:k]:
                    yield (mul(x, y) ^ mul(y, x)) << (width * i)
        for x in E[0, 1]:
            for y in E[1, 0]:
                yield mul(x, y) | (mul(y, x) << width)

    relations = sorted(eliminate(diagonal_relations()).items(), reverse=True)

    def residue(x):
        for i, r in relations:
            if (x >> i) & 1:
                x ^= r
        return x

    def dimension(i, j):
        # Only an opposite corner can give a product with nonzero diagonal.
        # The rank is the dimension after quotienting by the radical.
        def pairing(x):
            return sum(residue(mul(x, y) << (i * width)) << (2 * width * k)
                       for k, y in enumerate(E[j, i]))

        return len(eliminate(pairing(x) for x in E[i, j]))

    return tuple(dimension(i, j) for i, j in ((0, 0), (1, 1), (0, 1), (1, 0)))
