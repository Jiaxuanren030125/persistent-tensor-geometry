"""Finite checks for ShortCost.tex. Run with python -B verify.py.

No external dependencies or input files. The test grids do not prove the
quantifiers over fields, auxiliary diagrams, delays or multiplicities.
"""
from fractions import Fraction as Q
from itertools import combinations, pairwise, product
from math import ceil, comb

if not __debug__:
    raise RuntimeError("Run without -O to enable the checks.")


def reduce_vector(v, rows, f):
    v = {k: a % f for k, a in v.items() if a % f}
    while v:
        i = min(v)
        if i not in rows:
            break
        a = v[i]
        for k, b in rows[i].items():
            c = (v.get(k, 0) - a * b) % f
            if c:
                v[k] = c
            else:
                v.pop(k, None)
    return v


def span(vectors, f):
    rows = {}
    for vector in vectors:
        v = reduce_vector(vector, rows, f)
        if v:
            i = min(v)
            t = pow(v[i], -1, f)
            rows[i] = {j: t * a % f for j, a in v.items()}
    return rows


def exterior_inputs(p):
    indices = range(2 * p + 1)
    ilist = list(combinations(indices, p))
    jlist = list(combinations(indices, p + 1))
    labels = list(combinations(indices, 1)) + list(combinations(indices, 2))
    return ilist, jlist, labels


def wedge(i, I, target):
    if i in I:
        return None
    return target[tuple(sorted((*I, i)))], (-1) ** sum(j < i for j in I)


def source_spaces(p, f):
    """U_v and W_v in lexicographic exterior bases, and all constraints v ^ T(U_v)=0."""
    ilist, jlist, labels = exterior_inputs(p)
    indices = range(2 * p + 1)
    D = len(ilist)

    def subspace(label, degree, basis):
        target = {I: j for j, I in enumerate(basis)}
        generators = []
        for K in combinations(indices, degree - 1):
            generators.append(dict(wedge(i, K, target) for i in label if i not in K))
        return list(span(generators, f).values())

    target = {I: j for j, I in enumerate(combinations(indices, p + 2))}
    equations = []
    spaces = []
    for label in labels:
        U = subspace(label, p, ilist)
        W = subspace(label, p + 1, jlist)
        assert len(U) == comb(2 * p, p - 1)
        assert len(W) == comb(2 * p, p)
        spaces.append((U, W))
        for x in U:
            constraints = {}
            for j, J in enumerate(jlist):
                for i in label:
                    if i not in J:
                        k, sign = wedge(i, J, target)
                        row = constraints.setdefault(k, {})
                        for col, a in x.items():
                            row[D * j + col] = sign * a
            equations.extend(constraints.values())
    assert D * D - len(span(equations, f)) == 2 * p + 1
    return spaces


def exterior_rank(p, n, f, toeplitz):
    """Compute the complete matrix rank from its signed exterior columns."""
    ilist, jlist, _ = exterior_inputs(p)
    target = {J: j for j, J in enumerate(jlist)}
    if toeplitz:
        assert n == p + 1
        mats = [[(k + i - p, k, 1) for k in range(n) if 0 <= k + i - p < n]
                for i in range(2 * p + 1)]
        expected = n * len(ilist)
    else:
        assert n in (2, 3)
        # In the cyclic exterior basis the three coefficient blocks are -C', B', -I.
        mats = [[(1, 0, -1)], [(0, 1, 1)], [(k, k, -1) for k in range(n)]]
        if n == 3:
            mats[0] = [(2, 0, -1), (1, 2, -1)]
            mats[1].append((1, 2, 1))
        expected = n * (comb(2 * p, p) + comb(2 * p - 2, p - 1))

    def columns():
        for I in ilist:
            for col in range(n):
                v = {}
                for i, mat in enumerate(mats):
                    if i in I:
                        continue
                    j, sign = wedge(i, I, target)
                    for row, c, a in mat:
                        if c == col:
                            v[j * n + row] = sign * a
                yield v

    rank = len(span(columns(), f))
    assert rank == expected, (p, n, f, toeplitz, rank, expected)
    return rank


def chain_map(p, h):
    """Use wedge by e_0 as the rank-r map and pair complements in sorted order."""
    ilist, jlist, _ = exterior_inputs(p)
    D = len(ilist)
    a, b = ceil(1 / h), ceil(3 / h)
    r = comb(2 * p, p)
    target = {J: j for j, J in enumerate(jlist)}
    unused = iter(j for j, J in enumerate(jlist) if 0 not in J)
    total = D
    forward = {}
    for i, I in enumerate(ilist):
        ell, out = (a, target[(0, *I)]) if 0 not in I else (b, next(unused))
        path = [i, *range(total, total + ell - 1), out]
        total += ell - 1
        for u, v in pairwise(path):
            forward[u] = v
    backward = {v: u for u, v in forward.items()}
    assert set(forward) == set(backward) == set(range(total))
    assert total - D == r * (a - 1) + (D - r) * (b - 1)
    # Direct expansion of the projected transfer coefficients on a basis.
    degrees = []
    for i, I in enumerate(ilist):
        j = i
        for depth in range(b):
            j = forward[j]
            if j < D:
                break
        assert j < D
        assert depth == (a - 1 if 0 not in I else b - 1)
        degrees.append(depth)
    assert sum(degrees) == total - D
    # Assemble the complete finite input-to-output map and final auxiliary
    # fibre map of the linear recurrence from impulse responses on the projected paths.
    horizon = b - 1
    outputs, both = [], []
    for time, index in product(range(horizon), range(D)):
        j = index
        for step in range(time, horizon):
            j = forward[j]
            if j < D:
                outputs.append({D * step + j: 1})
                both.append(outputs[-1])
                break
        else:
            outputs.append({})
            both.append({D * horizon + j: 1})
    assert len(span(outputs, 2)) == r * (b - a)
    assert len(span(both, 2)) == D * horizon
    assert D * horizon - len(span(outputs, 3)) == total - D
    return forward, backward, D, total - D


def check_word_filtrations(p, h, f, spaces):
    forward, backward, D, rank = chain_map(p, h)
    full = [{i: 1} for i in range(D)]
    tests = 0

    def test(flags):
        # S(t+h) is generated by extending S(t), plus one-letter inputs.
        # For each projected vector also check its *other* component.
        count = 0
        for phase in (0, h / 3, 2 * h / 3):
            t = -1 - h + phase
            S = {}
            while t < 6:
                X, Y = flags(t)
                X1, Y1 = flags(t + h)
                next_vectors = []
                for transform, source, destination in ((forward, X, Y1), (backward, Y, X1)):
                    endpoint = span(destination, f)
                    for vector in (*source, *S.values()):
                        out = {transform[k]: x for k, x in vector.items()}
                        external = {k: x for k, x in out.items() if k < D}
                        assert not reduce_vector(external, endpoint, f), (f, h, p, t, vector)
                        next_vectors.append({k: x for k, x in out.items() if k >= D})
                        count += 1
                next_S = span(next_vectors, f)
                assert all(not reduce_vector(v, next_S, f) for v in S.values())
                if t + h >= 5:
                    assert len(next_S) == rank
                S = next_S
                t += h
        return count

    for (U, W), gap in product(spaces, (Q(0), Q(1, 2), Q(1), Q(3, 2), Q(2))):
        # Along a diagonal, gap is the time from entry into B to entry into C.
        def flags(t):
            return ([] if t < -1 else U if t < gap - 1 else full,
                    [] if t < 0 else W if t < gap else full)
        tests += test(flags)
    tests += test(lambda t: (full if t >= 1 else [], full if t >= 0 else []))
    return tests


def original_integrals(L):
    """Recompute the reviewer's A and G by exact cross-sections in T=H-2t."""
    H = 12 * L
    cuts = sorted({i * L + j for i in range(6) for j in (-1, 0, 1, 2)}
                  | {H, H + 1})
    intervals = list(pairwise(cuts))

    def low(x, y, m):
        x, y = x + m, y + m
        eligible = [i for i in range(6) if i * L <= x and (5 - i) * L <= y]
        if not eligible:
            return 0
        i = eligible[0]
        return 3 if len(eligible) > 1 or min(x - i * L, y - (5 - i) * L) >= 2 else 2 - m

    masses = [0, 0]
    cells = []
    for (x, u), (y, v) in product(intervals, repeat=2):
        dn, dm = low(x, y, 0), low(x, y, 1)
        for i, value in enumerate((dn, dm)):
            if max(x, y) < H + i:
                masses[i] += (u - x) * (v - y) * value
        if dm or dn:
            cells.append((x, u, y, v, dm, abs(dm - dn)))

    def section(twoT):
        integral = 0
        for x, u, y, v, dm, diff in cells:
            def area(w):
                return max(0, min(2 * u, w) - 2 * x) * max(0, min(2 * v, w) - 2 * y)
            integral += dm * area(twoT + 2) + (diff - dm) * area(twoT)
        return Q(integral, 4)

    times = sorted({x - i for x in cuts for i in (0, 1) if x - i <= H})
    G = sum((v - u) * (section(2 * u) + 4 * section(u + v) + section(2 * v)) / 12
            for u, v in pairwise(times))
    A = Q(sum(masses), 2)
    assert A == 387 * L**2 + 34
    assert G == A - 51 * L + 2
    earlier = G + 3 * L * (2 * L - 3)
    assert earlier - A == 6 * L**2 - 60 * L + 2
    improved = G + 2 * (H - 5 * L - 5)**2
    assert improved - A == 98 * L**2 - 191 * L + 52
    return A, G, earlier, improved


def main():
    # Degree-one coefficients in the trace-zero example over F2 and F4.
    # In the additive group of F4 the sum of two labels is their XOR.
    for q, expected in ((2, 2), (4, 3)):
        largest = max(sum(v != 0 for v in (x, y, x ^ y))
                      for x, y in product(range(q), repeat=2))
        assert largest == expected
    for L in (3, 6, 7, 10, 32, 2**22):
        A, G, earlier, improved = original_integrals(L)
        print(f"L={L}: A={A}, G={G}, review={earlier}, new={improved}, new-A={improved-A}")
    counts = 0
    for p in range(1, 5):
        ranks = []
        for f in (2, 3, 5):
            ranks = [exterior_rank(p, p + 1, f, True),
                     exterior_rank(p, 2, f, False),
                     exterior_rank(p, 3, f, False)]
        print(f"p={p}: ranks (Toeplitz, two copies, three copies)={ranks} over F2, F3, F5")
    for p in (1, 2):
        for f in (2, 3):
            spaces = source_spaces(p, f)
            delays = [Q(1, 2), Q(2, 3), Q(1), Q(7, 5), Q(3, 2), Q(3)]
            if p == 1:
                delays += [Q(1, 4), Q(1, 3), Q(3, 7), Q(3, 4), Q(13, 14),
                           Q(101, 100), Q(149, 100), Q(5, 2), Q(299, 100), Q(4)]
            for h in delays:
                counts += check_word_filtrations(p, h, f, spaces)
    print(f"Checked {counts} projected generator transitions in the two word filtrations.")
    assert Q(5, 3) * (1 - Q(56, 10**4)) > Q(33, 20)
    for p in range(1, 60):
        D, r = comb(2 * p + 1, p), comb(2 * p, p)
        assert Q(3 * D - 2 * r, D) == 2 - Q(1, 2 * p + 1)
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
