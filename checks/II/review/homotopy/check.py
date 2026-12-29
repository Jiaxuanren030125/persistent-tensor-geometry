"""Finite auxiliary checks for the R2 homotopy-distance audit.

Standard Python, no dependencies. No formal or exhaustive verification of
topological statements is implied by the finite linear and clock calculations.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
import json

k = range(3)
zero = (0, 0)
x, y = (1, 0), (0, 1)
O = {zero}
A = {(a, 0) for a in k}
B = {(0, b) for b in k}
V = set(product(k, repeat=2))
P = {(a, a) for a in k}
Q = {(a, -a % 3) for a in k}


@dataclass
class Data:
    name: str
    space: set
    marks: tuple


H = Data("H", O, (O, O, O, O))
M0 = Data("M0", A, (A, O, O, O))
M1 = Data("M1", V, (A, B, P, O))
M2 = Data("M2", V, (A, B, V, Q))
M3 = Data("M3", A, (A, O, A, A))
N0 = Data("N0", B, (O, B, O, O))
N1 = Data("N1", V, (A, B, O, P))
N2 = Data("N2", V, (A, B, P, V))
N3 = Data("N3", B, (O, B, B, B))
end = Data("1", O, (O, O, O, O))
M = (H, H, M0, M1, M2, M3, end, end, end, end, end)
N = (H, H, N0, N1, N2, N3, end, end, end, end, end)


def linear(a, b=0, c=0, d=0):
    def out(v):
        u, w = v
        return ((a*u + b*w) % 3, (c*u + d*w) % 3)
    return out


identity = linear(1, 0, 0, 1)
twist = linear(2, 0, 0, 1)
negation = linear(2, 0, 0, 2)
px = linear(1)
py = linear(0, 0, 0, 1)
mx = linear(2)
z = linear(0)
ma = (z, z, identity, identity, px, z, z, z, z, z)
na = (z, z, identity, identity, py, z, z, z, z, z)
forward = (z, z, identity, identity, py, z, z, z, z, z)
reverse = (z, z, identity, twist, mx, z, z, z, z, z)


def allowed(src, tgt, f):
    for s, t in zip((src.space,) + src.marks, (tgt.space,) + tgt.marks):
        for v in s:
            if f(v) not in t:
                return False
    return True


def central(src, tgt):
    return [coeff for coeff in product(k, repeat=4) if allowed(src, tgt, linear(*coeff))]


def normal_coordinate_check(src, tgt, f):
    # For every vector of the normal group, check coordinates that govern
    # each generator action and the subspace formula used in the proof.
    assert allowed(src, tgt, f)
    rec = tuple(set() for _ in range(4))
    n = 0
    for vector in product(src.space, *src.marks):
        n += 1
        base, *copies = vector
        for i in range(4):
            u = copies[i]
            assert f(u) in tgt.marks[i]
            # The i-th cyclic generator adds u to the base coordinate.
            add = tuple((a+b) % 3 for a, b in zip(base, u))
            assert f(add) == tuple((a+b) % 3 for a, b in zip(f(base), f(u)))
            if all(w == zero for w in copies[:i]):
                rec[i].add(u)
        assert f(negation(base)) == negation(f(base))
    assert rec == src.marks
    return n


def test_maps():
    count = 0
    ret = []
    for X, Y, xx, yy, f, g, sign in [
        (M, N, ma, na, forward, reverse, negation),
        (N, M, na, ma, reverse, forward, identity),
    ]:
        for i in range(6):
            assert allowed(X[i], X[i+1], xx[i])
            count += normal_coordinate_check(X[i], Y[i+1], f[i])
            for v in X[i].space:
                assert yy[i+1](f[i](v)) == f[i+1](xx[i](v))
                assert g[i+1](f[i](v)) == sign(xx[i+1](xx[i](v)))
                # The delay-two strict crossings project to the quotient H.
                assert xx[i+3](xx[i+2](xx[i+1](xx[i](v)))) == zero
            if X[i] is not end and X[i+2] is not end:
                ret.append([X[i].name, X[i+2].name])
                dims = {"H": 2, "M0": 3, "M1": 4, "M2": 5, "M3": 6,
                        "N0": 3, "N1": 4, "N2": 5, "N3": 6}
                assert dims[X[i+2].name] >= dims[X[i].name]+1
    fw, bw = central(M1, N2), central(N1, M2)
    assert set(fw) == {(u, 0, 0, u) for u in k}
    assert set(bw) == {(v, 0, 0, -v % 3) for v in k}
    possible = [(f, g) for f in fw for g in bw
                if g[0] * f[0] % 3 == 1 and f[3] * g[3] % 3 == 1]
    assert not possible
    # A sub-unit forward comparison kills the first mark immediately.
    assert all(linear(*mat)(x) == zero for mat in central(M0, N0))
    return {"normal_source_vectors": count, "two_step_skeleton_checks": ret,
            "central_forward": fw, "central_reverse": bw, "strict_options": possible}


def automorphisms():
    # Modulo 3, the cyclic generators of orders 3,9,27,81 transform by an
    # invertible upper triangular matrix. In every scalar component, the
    # first nonzero output coordinate remains the same after recombination.
    count = 0
    witness = list(product(k, repeat=4))
    index = lambda v: next((j for j, x in enumerate(v) if x), 4)
    for diag in product([1, 2], repeat=4):
        for free in product(k, repeat=6):
            a, b, c, d = diag
            e, f, g, h, i, j = free
            for v in witness:
                r, s, t, u = v
                w = (a*r % 3, (e*r+b*s) % 3,
                     (f*r+g*s+c*t) % 3, (h*r+i*s+j*t+d*u) % 3)
                assert index(v) == index(w)
            count += 1
    assert count == 11664
    return count


def check_clock(low, high, affine, desired):
    # For all s in [low,high), affine inequalities can be checked at both
    # ends, allowing equality at the excluded end for strict upper bounds.
    for (a,b), (c,d) in zip(affine, desired, strict=True):
        assert c <= a+b*low < d
        assert c <= a+b*high <= d
    return len(desired)


def clocks():
    counts = {}
    counts["arrow"] = check_clock(1, 2, [(2,-1), (2,0), (2,1), (2,2), (2,0), (2,1)],
                                   [(0,2), (2,3), (3,4), (4,6), (2,4), (2,4)])
    counts["group"] = check_clock(F(3,2), 2, [(0,0), (1,0), (0,1), (1,1), (0,2)],
                                  [(0,1), (1,2), (1,2), (2,3), (3,4)])
    counts["five"] = check_clock(1, F(5,4), [(0,0), (1,0), (0,2), (1,2), (0,4)],
                                 [(i,i+1) for i in range(5)])
    counts["stretched"] = check_clock(F(3,2), 2, [(0,0), (2,0), (0,2), (2,2), (0,4)],
                                      [(0,2), (2,3), (3,5), (5,6), (6,8)])
    cuts = [0, 2, 3, 4, 5, 6, 8]
    idx = lambda t: max(i for i,c in enumerate(cuts) if c <= t)
    pairs = {(idx(t), idx(t+4)-3) for t in range(4)}
    assert pairs == {(0,0), (0,1), (1,2), (2,2)}
    counts["split"] = sorted(pairs)
    return counts


if __name__ == "__main__":
    assert __debug__
    print(json.dumps({"maps": test_maps(), "triangular": automorphisms(), "clocks": clocks()},
                     indent=2))
