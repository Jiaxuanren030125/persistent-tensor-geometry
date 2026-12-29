"""Replay the examples and exhaustive comparisons with Python 3.9+."""

from collections import Counter
from functools import cache
from itertools import product

from radical import (Rep, ambient, at, compressed, corner_dims, delta, dot, expanded,
                     lift, pack, pivots, rank, reduce_mod, scale, unit)


def loop(*rows):
    return Rep((len(rows),), ((0, 0, rows),))


def edge(a):
    return Rep((1, 1), ((0, 1, (str(a),)),))


def fork(a, b):
    return Rep((1, 1, 2), ((0, 2, tuple(a)), (1, 2, tuple(b))))


def square(a, b, c, d):
    return Rep((1, 1, 1, 1), ((0, 1, (a,)), (0, 2, (b,)), (1, 3, (c,)), (2, 3, (d,))))


# Independent GL test. Multiply binary polynomials and reduce modulo X^2 + X + 1.
def scalar(u, v):
    s = 0
    for a, b in zip(u, v):
        z = ((int(a) & 1) * int(b)) ^ (((int(a) >> 1) * int(b)) << 1)
        s ^= z ^ (7 if z & 4 else 0)
    return s


@cache
def gl(n, q):
    vectors = tuple(product(range(q), repeat=n))
    return tuple(M for M in product(vectors, repeat=n)
                 if all(any(scalar(r, x) for r in M) for x in vectors[1:]))


def brute_iso(U, V, q):
    if U.dims != V.dims:
        return False
    for P in product(*(gl(n, q) for n in U.dims)):
        if all(scalar(P[t][i], (row[j] for row in f)) == scalar(g[i], (row[j] for row in P[s]))
               for (s, t, f), (_, _, g) in zip(U.arrows, V.arrows)
               for i in range(U.dims[t]) for j in range(U.dims[s])):
            return True
    return False


def elements(rows, q):
    S = {0}
    for x in rows:
        S = {y ^ scale(x, a) for y in S for a in range(q)}
    return S


def brute_radical(A, S):
    one = next(i for i in S if all(A.mul(i, y) == A.mul(y, i) == y for y in S))
    units = {x for x in S if any(A.mul(x, y) == one for y in S)}
    return {x for x in S if all((one ^ A.mul(x, y)) in units for y in S)}


def check_expansion(name, A, expected, iso):
    E, C, H, J = compressed(A)
    dims = corner_dims(A, E, J)
    cert = expanded(A)
    small = expanded(A, compact=True)
    profile = tuple(map(len, (E, C, H, J)))
    assert (profile, dims) == expected, (name, profile, dims)
    assert dims == cert["dims"] and dims[2] == dims[3] and (delta(dims) == 0) == iso
    assert delta(dims) == delta(cert["full"]) - delta(cert["nat"])
    S = elements(E, A.q)
    Jset = brute_radical(A, S)
    assert Jset == elements(J, A.q) == elements(cert["J"], A.q)
    assert elements(H, A.q) == elements(cert["H"], A.q)
    assert small["dims"] == dims and Jset == elements(small["J"], A.q)
    assert elements(H, A.q) == elements(small["H"], A.q)
    graph = pivots(cert["graph"])
    assert len(graph) == len(E) + len(C) and all(not reduce_mod(c, graph) for c in C)
    old, first = set(), set()
    comm = pivots(C)
    for x in S:
        pair = (x << (2 * A.w)) | (A.frobenius(x) ^ x)
        assert reduce_mod(pair, graph) == 0
        if not reduce_mod(A.frobenius(x), comm):
            first.add(x)
        power, exponent = x, 1
        while exponent < A.w:
            power = A.frobenius(power)
            exponent *= A.q
        if not reduce_mod(power, comm):
            old.add(x)
    assert old == elements(J + C, A.q)
    if name == "nil index three":
        assert len(first) == 2 and len(old) == 4
    print(f"{name:17} q={A.q} E,C,H,J={profile} corners={dims} delta={delta(dims)} iso={iso}")
    print(f"  D={cert['D']} K={cert['K']} aux={cert['aux']} K_c={cert['full']} L_c={cert['nat']} compact K={small['K']}")
    return Jset


def witness(A, x):
    """Solve the actual linear lift with x fixed. Do not substitute a tensor power."""
    D, _ = lift(A)
    w = A.w
    # Put the constant in coordinate zero and solve the remaining pivot equations.
    aug = [r << 2 for r in D] + [unit(1 + w + i) ^ at(x, i) for i in range(w)]
    p = pivots(aug)
    assert 0 not in p
    sol = 1
    for j, r in sorted(p.items()):
        sol |= unit(j, dot(r, sol))
    sol >>= 2
    assert all(dot(r, sol) == 0 for r in D)
    assert (sol >> (2 * w)) & (unit(w) - 1) == x
    v = sol & (unit(w) - 1)
    tensor = (sol >> (4 * w)) & (unit(w**A.q) - 1)
    diag = sum(unit(i * sum(w**k for k in range(A.q)), at(x, i)) for i in range(w))
    naive = 0
    for i in range(w):
        naive ^= scale(A.frobenius(unit(i)), at(x, i))
    # These particular centralizers are commutative, so the lifted output is unique.
    assert tensor != diag and naive != (v ^ x) == A.frobenius(x)
    def show(y):
        return ''.join(str(at(y, i)) for i in range(w))
    print(f"  fixed x={show(x)} diagonal product={show(naive)} solved product={show(v ^ x)}")


def loop_factors(U):
    """Elementary divisors of a 2x2 binary matrix from trace and determinant."""
    a, b, c, d = (int(x) for row in U.arrows[0][2] for x in row)
    det = a * d ^ b * c
    if a ^ d:
        return Counter({"F4": 1}) if det else Counter({("S", 0): 1, ("S", 1): 1})
    return Counter({("J", det): 1}) if b or c else Counter({("S", a): 2})


def fork_factors(U):
    """Each distinct nonzero image line supports one summand."""
    factors, lines = Counter(), {}
    for s, _, col in U.arrows:
        if col == ("0", "0"):
            factors[(s,)] += 1
        else:
            lines.setdefault(col, []).append(s)
    for sources in lines.values():
        factors[tuple(sources) + (2,)] += 1
    factors[(2,)] = 2 - len(lines)
    return factors


def thin_factors(U):
    """For the binary square and scalar arrow, use connected nonzero supports."""
    edges = {(s, t) for s, t, f in U.arrows if f[0] != "0"}
    pieces = [{i} for i in range(len(U.dims))]
    for s, t in edges:
        touching = [p for p in pieces if s in p or t in p]
        pieces = [p for p in pieces if p not in touching] + [set.union(*touching)]
    return Counter((frozenset(p), frozenset(e for e in edges if e[0] in p)) for p in pieces)


def pairing(X, Y):
    return sum((2 if k == "F4" else 1) * n * Y[k] for k, n in X.items())


def exhaustive(name, family, q, factors):
    hist = Counter()
    for U, V in product(family, repeat=2):
        A = ambient(U, V, q)
        E, _, _, J = compressed(A)
        dims = corner_dims(A, E, J)
        X, Y = factors(U), factors(V)
        assert dims == (pairing(X, X), pairing(Y, Y), pairing(X, Y), pairing(Y, X)), (U, V, dims)
        d = delta(dims)
        assert d >= 0 and dims[2] == dims[3] and (d == 0) == brute_iso(U, V, q), (U, V, d)
        hist[d] += 1
    print(f"{name:17} q={q} pairs={sum(hist.values())} delta counts={dict(sorted(hist.items()))}")


def main():
    if not __debug__:
        raise SystemExit("Use Python without -O so all checks run")
    for a, b in product(range(4), repeat=2):
        assert scale(a, b) == scalar((a,), (b,))
    cases = [
        ("zero", loop(), loop(), 2, (0, 0, 0, 0), (0, 0, 0, 0)),
        ("matrix algebra", loop("1"), loop("1"), 2, (4, 3, 3, 0), (1, 1, 1, 1)),
        ("different arrows", edge(1), edge(0), 2, (5, 2, 2, 2), (1, 2, 0, 0)),
        ("dual numbers", loop("11", "11"), loop(), 2, (2, 0, 1, 1), (1, 0, 0, 0)),
        ("nil index three", loop("010", "001", "000"), loop(), 2, (3, 0, 2, 2), (1, 0, 0, 0)),
        ("conjugate dual", loop("01", "00"), loop("11", "11"), 2, (8, 6, 7, 4), (1, 1, 1, 1)),
        ("conjugate field", loop("01", "11"), loop("11", "10"), 2, (8, 6, 7, 0), (2, 2, 2, 2)),
        ("both invertible", loop("11", "01"), loop("01", "11"), 2, (4, 0, 2, 1), (1, 2, 0, 0)),
        ("F4 over F2", loop("01", "11"), loop(), 2, (2, 0, 1, 0), (2, 0, 0, 0)),
        ("F16 over F4", loop("02", "11"), loop(), 4, (2, 0, 1, 0), (2, 0, 0, 0)),
        ("F4 dual numbers", loop("12", "31"), loop(), 4, (2, 0, 1, 1), (1, 0, 0, 0)),
        ("F4 matrix algebra", loop("2"), loop("2"), 4, (4, 3, 3, 0), (1, 1, 1, 1)),
    ]
    for name, U, V, q, profile, dims in cases:
        A = ambient(U, V, q)
        iso = brute_iso(U, V, q)
        J = check_expansion(name, A, (profile, dims), iso)
        if name in ("dual numbers", "F4 over F2", "F16 over F4", "F4 dual numbers"):
            witness(A, pack(int(c) for row in U.arrows[0][2] for c in row))
        if q == 4:
            e, c, h, j = profile
            expected = ((2 * e, 2 * c, e + h, 2 * j), tuple(2 * n for n in dims))
            J2 = check_expansion("F2 restriction", A.binary(), expected, iso)
            assert {pack((x >> k) & 1 for k in range(2 * A.w)) for x in J} == J2
    exhaustive("loop dimension 2", [loop(s[:2], s[2:]) for s in product("01", repeat=4)], 2, loop_factors)
    exhaustive("fork (1,1,2)", [fork(a, b) for a, b in product(("00", "01", "10", "11"), repeat=2)], 2, fork_factors)
    exhaustive("commuting square", [square(a, b, c, d) for a, b, c, d in product("01", repeat=4)
                                   if int(a) * int(c) == int(b) * int(d)], 2, thin_factors)
    exhaustive("scalar arrow", [edge(a) for a in range(4)], 4, thin_factors)
    print("PASS")


if __name__ == "__main__":
    main()
