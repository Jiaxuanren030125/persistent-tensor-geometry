"""Independent finite arithmetic for the long-window argument in REPORT.md.

Run python -B exact_windows.py. No third-party modules or drafts are imported.
"""
from fractions import Fraction as Q
from itertools import pairwise, product


if not __debug__:
    raise RuntimeError("Assertions must be active.")


def fibre(L, module, point):
    """A dimension and the index of the source subspace, if proper."""
    shift = int(module == 'M')
    if max(point) >= 12 * L + shift:
        return 0, None
    x, y = (u + shift for u in point)
    eligible = [i for i in range(6) if x >= i * L and y >= (5-i)*L]
    if not eligible:
        return 0, None
    i = eligible[0]
    if len(eligible) > 1 or min(x-i*L, y-(5-i)*L) >= 2:
        return 3, None
    return 2 - shift, i


def integrals(L):
    """Integrate ranks directly in lower grade w and time t, without strip formulas."""
    H = 12 * L
    cuts = sorted({i * L + j for i in range(6) for j in (-1, 0, 1, 2)}
                  | {H, H+1})
    intervals = list(pairwise(cuts))
    m = n = G = 0
    for (a, b), (c, d) in product(intervals, repeat=2):
        area = (b-a)*(d-c)
        dm = fibre(L, 'M', (a, c))[0]
        dn = fibre(L, 'N', (a, c))[0]
        m += area * dm
        n += area * dn
        if a == c:
            assert b == d
            mean_max = a + Q(2*(b-a), 3)
        elif a > c:
            assert a >= d
            mean_max = Q(a+b, 2)
        else:
            assert c >= b
            mean_max = Q(c+d, 2)
        # The two caps are cuts. Up to t_N both ranks equal their
        # initial dimensions. Between t_N and t_M only M can survive.
        tn = max(Q(0), (H - mean_max)/2)
        tm = max(Q(0), (H + 1 - mean_max)/2)
        G += area * (abs(dm - dn) * tn + dm * (tm - tn))
    A = Q(m+n, 2)
    assert A == 387 * L**2 + 34
    assert G == A - 51*L + 2
    gap = G + 3*L*(2*L - 3) - A
    assert gap == 6*L**2 - 60*L + 2
    return A, G, gap


def star_samples(L, h):
    """Include points where window ends lie in full fibres but the images are proper."""
    assert 0 < h < 1
    W = [h, (1+3*h)/4, (3+h)/4, Q(1), Q(L, 2), L - 1 - h/3]
    anchors = [(i*L, (5-i)*L) for i in range(6)] + [(5*L, 5*L)]
    checks = 0
    for x, y in product(W, repeat=2):
        if min(x, y) >= 1:
            continue
        assert h <= min(x,y) and max(x,y) < L-1
        for t in (0, h, Q(1, 2), 1, L, 3*L):
            for i, (u, v) in enumerate(anchors):
                p = (u + x + t, v + y + t)
                for module, r in product(('M', 'N'), (t, t+h)):
                    low = fibre(L, module, tuple(a-r for a in p))
                    high = fibre(L, module, tuple(a+r for a in p))
                    desired = (3, None) if i == 6 else (1 + int(module == 'N'), i)
                    assert low == desired
                    assert high in (desired, (3, None))
                    if t == 3*L:
                        assert high == (3, None)
                    checks += 1
    return checks


if __name__ == '__main__':
    checks = 0
    for L in (3, 4, 9, 10, 11, 14, 32, 2**22):
        A, G, gap = integrals(L)
        print(f'L={L}  A={A}  G={G}  lower_bound_minus_A={gap}')
        for h in (Q(1, 997), Q(1, 9), Q(1, 2), Q(99, 100)):
            checks += star_samples(L, h)
    print(f'{checks} sampled windows')
    p = 159 + Q(1, 16)
    assert p*(1-Q(1, 4096)) - (159+Q(1,64)) == Q(527, 65536)
    assert (159+Q(1,4))*(1-Q(1,4096)) > 159+Q(1,5)
