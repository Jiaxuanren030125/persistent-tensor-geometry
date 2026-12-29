"""Finite cross-checks for REPORT.md. No external packages, downloads, or writes."""

from functools import cache
from itertools import combinations_with_replacement, product


def chi(x):
    return 1 - 2 * (x.bit_count() & 1)


@cache
def subsets(x):
    out = []
    y = x
    while y:
        out.append(y)
        y = (y - 1) & x
    return tuple(out) + (0,)


def span(vectors):
    basis = {0}
    for v in vectors:
        basis |= {x ^ v for x in basis}
    return basis


def direct(n, spaces):
    coefficient = 0
    selector = [0] * (1 << n)
    for columns in product(*spaces):
        u = span(columns)
        sign = 1
        for v in columns:
            sign *= chi(v)
        coefficient -= sign * (len(u).bit_length() - 1)
        for t in u:
            selector[t] += sign * chi(t)
    return coefficient, tuple(selector)


@cache
def binary(n, columns):
    return direct(n, tuple(subsets(w) for w in columns))


def delete(columns, mask):
    return tuple(w for j, w in enumerate(columns) if not (mask >> j & 1))


def marked(n, columns):
    out = []
    for mask in range(1 << len(columns)):
        _, p = binary(n, delete(columns, mask))
        for j, w in enumerate(columns):
            if mask >> j & 1:
                p = tuple(sum(p[t ^ v] for v in subsets(w)) for t in range(1 << n))
        out.append(p)
    return out


def components(n, columns):
    parts = [1 << i for i in range(n)]
    for w in columns:
        touching = [p for p in parts if p & w]
        parts = [p for p in parts if not p & w] + [sum(touching)]
    return parts


def percolation(n, columns):
    pairs = [w for w in columns if w.bit_count() == 2]
    answer = [0] * (1 << n)
    for mask in range(1 << len(pairs)):
        parts = components(n, delete(pairs, mask))
        for t in range(1 << n):
            if all(chi(p & t) == -1 for p in parts):
                answer[t] += 1
    return tuple(answer)


def universal_row(n, columns, b):
    # Equation (4) without solving for the coefficients of any lift.
    rowbit = 1 << b
    sums = [0] * (1 << n)
    hits = [0] * (1 << n)
    for choices in product(*(subsets(w ^ rowbit) for w in columns)):
        xor = 0
        for v in choices:
            xor ^= v
        u = span(choices)
        sums[xor] += len(u)
        if xor == 0:
            for t in u:
                hits[t] += len(u)
    return tuple((sums[t & ~rowbit] - chi(t) * hits[t & ~rowbit]) // 2
                 for t in range(1 << n))


def universal_column(n, columns):
    full = (1 << n) - 1
    rest = list(columns)
    rest.remove(full)
    answer = [0] * (1 << n)
    for choices in product(*(subsets(w) for w in rest)):
        if any(chi(y) < 0 for y in choices):
            continue
        u = span(choices)
        for t in range(1 << n):
            if t not in u:
                answer[t] += len(u)
    return tuple(answer)


def via_subspaces(n, columns):
    full = (1 << n) - 1
    spaces = {frozenset((0,))}
    for y in range(1, 1 << n):
        spaces.update([u | frozenset(v ^ y for v in u) for u in spaces])
    value = 0
    selector = [0] * (1 << n)
    for u in spaces:
        d = n + 1 - len(u).bit_length()
        if not d:
            continue
        mu = 1
        for i in range(1, d):
            mu *= 1 - (1 << i)
        for w in columns:
            mu *= sum(chi(y) for y in u if (y & (full ^ w)) == 0)
        value += mu
        for t in range(1 << n):
            if t not in u:
                selector[t] -= chi(t) * mu
    return value, tuple(selector)


def check_small():
    n = 3
    full = (1 << n) - 1
    counts = [0] * 5
    for m in range(1, 5):
        for columns in combinations_with_replacement(range(1, full + 1), m):
            if any(not any((w >> i) & 1 for w in columns) for i in range(n)):
                continue
            B, K = binary(n, columns)
            assert (B, K) == via_subspaces(n, columns)
            P = marked(n, columns)
            parts = components(n, columns)
            assert (B > 0) == (len(parts) == 1)
            assert B >= 0
            assert all((value > 0) == all(t & p for p in parts) and value >= 0
                       for t, value in enumerate(K))
            for mask, values in enumerate(P):
                for j in range(m):
                    if not (mask >> j & 1):
                        assert all(a <= b for a, b in zip(values, P[mask | (1 << j)]))
                        counts[1] += 1
            for j in range(m):
                assert P[1 << j][0] == B
            counts[0] += 1
            if all(w.bit_count() <= 2 for w in columns):
                assert K == percolation(n, columns)
                counts[2] += 1
            if full in columns:
                assert K == universal_column(n, columns)
                counts[3] += 1
            for b in range(n):
                if all((w >> b) & 1 for w in columns):
                    assert K == universal_row(n, columns, b)
                    counts[4] += 1
    return counts


def check_joins():
    # G1 and G2 each have three rows, with the common row indexed last in G1
    # and first in G2. The column join uses column zero in both graphs.
    pairs = [((1, 3, 6), (3, 6)), ((3, 5, 6), (7, 2))]
    checked = 0
    for left, right in pairs:
        L, R = marked(3, left), marked(3, right)
        rows = left + tuple(w << 2 for w in right)
        joined = marked(5, rows)
        for mask, values in enumerate(joined):
            l = mask & ((1 << len(left)) - 1)
            r = mask >> len(left)
            for t, value in enumerate(values):
                x, y = t & 3, t >> 2
                assert value == L[l][x] * R[r][y ^ 1] + L[l][x ^ 4] * R[r][y]
                checked += 1
        cols = (left[0] | (right[0] << 3),) + left[1:] + tuple(w << 3 for w in right[1:])
        joined = marked(6, cols)
        for mask, values in enumerate(joined):
            l = mask & ((1 << len(left)) - 2)
            r = (mask >> len(left)) << 1
            for t, value in enumerate(values):
                x, y = t & 7, t >> 3
                p, q = L[l][x], L[l | 1][x]
                s, u = R[r][y], R[r | 1][y]
                assert value == q * u - (0 if mask & 1 else (q - p) * (u - s))
                checked += 1
    return checked


@cache
def gauss(n, d):
    if d < 0 or d > n:
        return 0
    if d == 0:
        return 1
    return gauss(n - 1, d) + (1 << (n - d)) * gauss(n - 1, d - 1)


@cache
def fourier(n, r, m=None):
    if m is None:
        m = n
    assert r > 0
    total = 0
    for d in range(n - r + 1):
        mu = 1
        for j in range(1, n - d):
            mu *= 1 - (1 << j)
        total += gauss(n - r, d) * (1 << (m * d)) * mu
    return total


def binary_rank(columns):
    basis = {}
    for v in columns:
        while v:
            k = v.bit_length()
            if k in basis:
                v ^= basis[k]
            else:
                basis[k] = v
                break
    return len(basis)


def cycle_board(parts):
    holes = []
    offset = 0
    for length in parts:
        holes.extend((1 << (offset + i)) | (1 << (offset + (i + 1) % length))
                     for i in range(length))
        offset += length
    return tuple(holes)


def dense_coefficient(parts):
    n = sum(parts)
    full = (1 << n) - 1
    holes = cycle_board(parts)
    options = [tuple(full ^ missing for missing in subsets(w)) for w in holes]
    counts = [0] * (n + 1)
    for board in product(*options):
        counts[binary_rank(board)] += 1
    assert counts[0] == 0
    total = sum(counts[r] * fourier(n, r) for r in range(1, n + 1))
    result, residue = divmod(total, 1 << (2 * n))
    assert residue == 0
    if n <= 5:
        assert result == binary(n, tuple(full ^ v for v in holes))[0]
    return result


def partitions(n, largest):
    if n == 0:
        yield ()
    for head in range(min(n, largest), 1, -1):
        for tail in partitions(n - head, head):
            yield (head,) + tail


def check_dense():
    cases = [parts for n in range(4, 8) for parts in partitions(n, n)]
    cases.append((2, 2, 2, 2))
    for parts in cases:
        b = dense_coefficient(parts)
        assert (b == 0 if parts == (2, 2) else b > 0)
        print("complement half-lengths", parts, "B =", b)


def walsh(values):
    out = list(values)
    step = 1
    while step < len(out):
        for start in range(0, len(out), 2 * step):
            for a in range(start, start + step):
                b = a + step
                out[a], out[b] = out[a] + out[b], out[a] - out[b]
        step *= 2
    return out


def check_fourier():
    count = 0
    for n, m in [(1, 3), (2, 3), (3, 2), (3, 3), (3, 4), (4, 3)]:
        full = (1 << n) - 1
        boards = [tuple((mask >> (n * j)) & full for j in range(m))
                  for mask in range(1 << (n * m))]
        spaces = list(map(span, boards))
        ranks = [len(u).bit_length() - 1 for u in spaces]
        frequencies = walsh([-r for r in ranks])
        for b, k in zip(frequencies[1:], ranks[1:]):
            assert b == fourier(n, k, m)
            assert (b > 0) == (k % 2 == 1)
        for t in range(1, 1 << n):
            transformed = walsh([chi(t) if t in u else 0 for u in spaces])
            for idx in range(1, len(boards)):
                rhs = -frequencies[idx]
                if all(chi(v & t) > 0 for v in boards[idx]):
                    rhs += (1 << m) * fourier(n - 1, ranks[idx], m)
                assert transformed[idx] == chi(t) * rhs
                count += 1
    return count


def main():
    checks = check_small()
    print("column multisets, increments, percolation, universal columns, universal rows:", checks)
    print("join entries:", check_joins())
    print("rectangular selector Fourier identities:", check_fourier())
    spaces = [span(cols) for cols in [(1, 2), (1, 4), (4, 8), (1, 14)]]
    b, k = direct(4, spaces)
    assert (b, k[12]) == (7, -1)
    print("noncoordinate example:", b, k[12])
    check_dense()


if __name__ == "__main__":
    main()
