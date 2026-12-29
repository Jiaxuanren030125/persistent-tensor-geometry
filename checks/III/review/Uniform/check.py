"""Finite diagnostics for REPORT.md. Run with python -B check.py, standard library."""
from collections import Counter
from fractions import Fraction
from itertools import product


# GF(2) matrices are pairs of columns, each a two-bit integer.
matrices = tuple(product(range(4), repeat=2))


def image(m, x):
    return (m[0] if x & 1 else 0) ^ (m[1] if x & 2 else 0)


def compose(m, n):
    return image(m, n[0]), image(m, n[1])


def rank(columns):
    basis = {}
    for x in columns:
        while x:
            lead = x.bit_length()
            if lead in basis:
                x ^= basis[lead]
            else:
                basis[lead] = x
                break
    return len(basis)


def stack(m, n):
    return tuple(a | (b << 2) for a, b in zip(m, n))


def star_cost(diagonal, outgoing, incoming):
    return rank(stack(diagonal, outgoing)) + rank(diagonal + incoming) - rank(diagonal)


def check_stars():
    # At one index arbitrary source restrictions and target transports.
    count = 0
    for diagonal, outgoing, incoming in product(matrices, repeat=3):
        old = star_cost(diagonal, outgoing, incoming)
        for r in matrices:
            assert star_cost(compose(diagonal, r), compose(outgoing, r), incoming) <= old
            assert star_cost(compose(r, diagonal), outgoing, compose(r, incoming)) <= old
            count += 2
    factored = 0
    for source, target, right, left in product(matrices, repeat=4):
        assert star_cost(compose(target, source), compose(right, source),
                         compose(target, left)) <= 2
        factored += 1
    return count, factored


def restrict(bar, cells, trim):
    """Pull a half-open bar back by the insertion of the trimmed cells."""
    def before(x):
        return sum(max(0, min(x, b - trim) - (a + trim)) for a, b in cells)
    return tuple(map(before, bar))


def pull(bars, cells, trim):
    return [b for bar in bars if (b := restrict(bar, cells, trim))[0] < b[1]]


def repeat(bars, j):
    return list(bars) * j


def check_reservations(q, j):
    """e=1/q. A contracts to zero. B slides into C. q is even.

    Also test a diagram on one spatial arrow. Use three distinct spatial
    types (identity arrow and its two vertex simples) tensored with the
    time bars. The identity type uses M,N as below and both simples use
    N,M. The two temporal comparisons already checked in both directions
    serve all three labels. Each labelled bar is indecomposable by its
    scalar endomorphisms, and the three labels cannot be interchanged.
    """
    assert q >= 4 and q % 2 == 0
    a, b, c = (0, 8*q), (2*q, 8*q), (3*q, 8*q)
    m, n = [a, b], [c]
    # Matching paths of length-one ticks certify the sampled comparisons.
    contraction = [(k, 8*q-k) for k in range(4*q+1)]
    slide = [(2*q+k, 8*q) for k in range(q+1)]
    for path in (contraction, slide):
        assert all(max(abs(x-u), abs(y-v)) <= 1
                   for (x, y), (u, v) in zip(path, path[1:]))
    assert contraction[-1][0] == contraction[-1][1]
    z = repeat(contraction[1:-1] + slide[1:-1], j)
    free, fixed = z, []
    old_events = []
    steps = 0
    charged = 0
    for stage in (1, 2):
        if stage == 1:
            cells = [(0, 2*q), (2*q, 3*q), (3*q, 8*q)]
            types, common = [a, b, c], []
        else:
            cells = [(0, 5*q)]
            assert m == [(0, 5*q), (q, 5*q)] and n == [(q, 5*q)]
            types, common = [(0, 5*q)], [(q, 5*q)]
        for tick in range(cells[-1][1]):
            left = sum(x <= tick < y for x, y in m)
            right = sum(x <= tick < y for x, y in n)
            assert left != right
            # Spatial dimensions are equal and arrow ranks are unequal.
            def spatial_signature(identity, simple):
                return (identity+simple, identity+simple), identity
            xdim, xrk = spatial_signature(left, right)
            ydim, yrk = spatial_signature(right, left)
            assert xdim == ydim and xrk != yrk
        # Each type in the scalar run occurs once in the identity channel
        # (two vertical bars) and once per simple (one vertical bar each).
        assert len(cells) <= 4*len(types)
        delta = min(y-x for x, y in cells)//2
        last = delta-1
        for t in range(last):
            left = repeat(m, j) + free + fixed
            right = repeat(n, j) + free + fixed
            old = fixed + repeat(common, j)
            probes = (left, right, free, old)
            before = [Counter(pull(xs, cells, t)) for xs in probes]
            after = [Counter(pull(xs, cells, t+1)) for xs in probes]
            for target in types:
                u = restrict(target, cells, t)
                v = restrict(target, cells, t+1)
                assert before[0][u] <= after[1][v] and before[1][u] <= after[0][v]
                gain = after[2][v] - before[2][u]
                atom = after[3][v] - before[3][u]
                assert gain >= 0 and atom >= 0 and gain + atom >= j
                if atom:
                    old_events.append((stage, t+1, atom))
                else:
                    assert gain >= j
                steps += 1
        kept = pull(free, cells, last)
        labels = {restrict(x, cells, last) for x in types}
        assert len(labels) == len(types)
        reserve_count = sum(y in labels for y in kept)
        charged += reserve_count
        assert reserve_count >= j * (last - len(old_events)) * len(types)
        if stage == 1:
            add, rest = [], []
            for bar in free:
                (add if restrict(bar, cells, last) in labels else rest).append(bar)
            fixed = pull(fixed + add, cells, delta)
            free = pull(rest, cells, delta)
            m, n = pull(m, cells, delta), pull(n, cells, delta)
    # The old B and C copies plus the input's common C reappear all at once.
    assert old_events == [(2, q, j*(q-1))]
    assert charged <= len(z)
    # The exact limit L/2=4 is bounded by e*beta(Z)/j in these cases.
    assert 4 <= Fraction(4*len(z), q*j)
    return steps


def check_unfolding():
    checked = 0
    for length, radius, horizon, spacing in product(range(1, 11), range(5), range(1, 6), range(1, 7)):
        # Integer cuts. A midpoint per phase unit integrates the step count exactly.
        count = 0
        for i in range(spacing):
            for v in range(-16, 17):
                x = 2*(i + spacing*v)+1
                count += max(x, 2*radius) < min(x+2*horizon, 2*(length-radius))
        assert count == (horizon+length-2*radius if length > 2*radius else 0)
        cap = Fraction(spacing, 3)
        upper = min(cap, Fraction(length, 2))
        integral = upper*(horizon+length-upper)
        assert integral <= (Fraction(horizon, 2)+cap)*length
        checked += 1
    return checked


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    restriction, factorization = check_stars()
    print("GF(2) star restrictions", restriction, "factorizations", factorization)
    cases = list(product((4, 6, 10, 20, 40), (1, 2, 7)))
    steps = sum(check_reservations(q, j) for q, j in cases)
    print("Two-stage cases with a fixed jump", len(cases), "multiplicity steps", steps)
    print("Window unfolding cases", check_unfolding())
    print("PASS")


if __name__ == "__main__":
    main()

