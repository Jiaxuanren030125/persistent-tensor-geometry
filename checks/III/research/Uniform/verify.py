"""Small exact checks for Uniform.tex using only the standard library."""
from fractions import Fraction as Q
from itertools import product
from math import ceil
import json


def zeros(m, n):
    return [[0] * n for _ in range(m)]


def rank(matrix, p):
    a = [row.copy() for row in matrix]
    r = 0
    for j in range(len(a[0]) if a else 0):
        pivot = next((i for i in range(r, len(a)) if a[i][j] % p), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        inv = pow(a[r][j], -1, p)
        for i in range(r + 1, len(a)):
            factor = a[i][j] * inv % p
            if factor:
                a[i] = [(x - factor * y) % p for x, y in zip(a[i], a[r])]
        r += 1
    return r


def inverse(matrix, p):
    n = len(matrix)
    a = [r + [int(i == j) for j in range(n)] for i, r in enumerate(matrix)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if a[i][j] % p)
        a[pivot], a[j] = a[j], a[pivot]
        inv = pow(a[j][j], -1, p)
        a[j] = [x * inv % p for x in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                c = a[i][j]
                a[i] = [(x - c * y) % p for x, y in zip(a[i], a[j])]
    return [row[n:] for row in a]


def arrows(degrees):
    x = zeros(sum(degrees) + len(degrees), sum(degrees))
    y = zeros(sum(degrees) + len(degrees), sum(degrees))
    t = 0
    for block, a in enumerate(degrees):
        for i in range(a):
            x[t + block + i][t + i] = 1
            y[t + block + i + 1][t + i] = 1
        t += a
    return x, y


def onto(degrees, source):
    n = len(degrees)
    b = [n - a for a in degrees]
    assert sum(b) == n
    sizes = [a + 1 - source for a in degrees]
    width = n + 1 - source
    rows = zeros((n - 1) * width, sum(sizes))
    for i in range(n - 1):
        for j in range(sizes[i]):
            rows[i * width + j + b[i]][sum(sizes[:i]) + j] = 1
        for j in range(sizes[i + 1]):
            rows[i * width + j][sum(sizes[:i + 1]) + j] = -1
    return rows


def align(degrees, p):
    n = len(degrees)
    src = onto(degrees, 1)
    sink = onto(degrees, 0)
    # The final monomial in the last block defines a coordinate on the kernel.
    sink.append([0] * (len(sink[0]) - 1) + [1])
    assert rank(sink, p) == len(sink)
    s_inv = inverse(src, p)
    target = arrows([n] * (n - 1))
    aligned = []
    for which, a in enumerate(arrows(degrees)):
        # The two multiplication arrows are coordinate embeddings.
        cols = [column.index(1) for column in zip(*a)]
        out = []
        for row in sink:
            line = [0] * len(cols)
            for j, k in enumerate(cols):
                if row[k]:
                    line = [(x + row[k] * y) % p for x, y in zip(line, s_inv[j])]
            out.append(line)
        assert out[:-1] == target[which]
        aligned.append(out[-1])
    assert not any(aligned[0])
    return aligned[1]


def test_row():
    count = 0
    for j, p in product([2, 3, 4, 6], [2, 3, 5]):
        n = 2 * j
        ya = align([n - 1] * n, p)
        yb = align([n - 2, n] * j, p)
        assert ya != yb
        count += 1
    return count


def sample_rank(v, z, t, w, j):
    s = Q(11, 4)
    center = [z[i] + v[i] * s for i in range(2)]
    if max(center) + t >= 10 * s:
        return 0
    dims = [j * (4*j-2), j * 4*j, j * (4*j-2), j * (4*j-2)]
    full = j * (8*j - 2)
    start = [x - t for x in center]
    for a in range(4):
        off = [start[0] - 2*s*a, start[1] - 2*s*(3-a)]
        if min(off) < 0:
            continue
        u = max(off)
        if u >= 3:
            return full
        if a < 3:
            return dims[a]
        return dims[a] - 1 + (u >= w) + (u >= 3-w)
    return 0


def test_loss():
    count = 0
    # Each phase is in the open set, with an additional test of exact ties.
    phases = [(Q(3, 2),) * 2, (Q(95, 64), Q(97, 64)),
              (Q(95, 64), Q(95, 64))]
    for j, h, z, t in product([2, 5], [Q(1), Q(3, 4), Q(1, 2),
            Q(1, 7), Q(2, 13)], phases, [Q(1, 64), Q(3, 64)]):
        times = [i*h for i in range(ceil(3/h))] + [Q(3)]
        for a, b in zip(times, times[1:]):
            for x, y in [(a, b), (3-a, 3-b)]:
                assert abs(x-y) <= h
        total = 0
        for v in product(range(10), repeat=2):
            lens = []
            for r in (t, t+h):
                values = [sample_rank(v, z, r, w, j) for w in times]
                lens.append((sum(values[:-1]), sum(values[1:])))
            assert lens[0][0] >= lens[1][1] and lens[0][1] >= lens[1][0]
            total += sum(lens[0]) - sum(lens[1])
        assert total == 4, (j, h, z, t, total)
        count += 1
    return count


def jordan_length(blocks, e):
    if not e:
        return 0
    # Build the two sink rows over F_3[u]/u^e, then expand over F_3.
    n = sum(blocks)
    m = zeros(4*n*e, 4*n*e)
    for row in range(4):
        for col in range(4):
            if (row, col) not in {(0,0),(0,2),(0,3),(1,2),(1,3),
                                   (2,2),(2,3),(3,1),(3,2),(3,3)}:
                continue
            for i in range(n):
                end = i+1 in {sum(blocks[:q]) for q in range(1,len(blocks)+1)}
                vals = [(i, 2)] if row in (1,3) and col == 3 else [(i, 1)]
                if row in (1,3) and col == 3 and not end:
                    vals.append((i+1, 1))
                shifts = [(0, 2), (1, 1)] if row in (2,3) and col == 3 else [(0, 1)]
                for l, c in vals:
                    for shift, value in shifts:
                        for degree in range(e-shift):
                            m[(row*n+i)*e+degree+shift][(col*n+l)*e+degree] += value*c
    return rank(m, 3)


def test_jordan():
    count = 0
    for m in range(2, 6):
        witnesses = []
        for parts in [(m, m), (m-1, m+1)]:
            prev = 0
            values = []
            for e in range(1, m+3):
                cur = jordan_length(parts, e)
                assert cur-prev == 8*m-sum(a >= e for a in parts)
                values.append(cur-prev)
                prev = cur
                count += 1
            witnesses.append(values)
        assert witnesses[0][:m-1] == witnesses[1][:m-1]
        assert abs(witnesses[0][m-1]-witnesses[1][m-1]) == 1
    return count



def all_subspaces(n):
    """All F_2 subspaces as frozensets of bit vectors."""
    seen = {frozenset({0})}
    for x in range(1, 1 << n):
        seen |= {w | frozenset(y ^ x for y in w) for w in seen}
    return seen


def test_vertical():
    """Exhaust two-step diagrams at one vertex up to rank normal form."""
    count = viable = 0
    for b, d in product(range(4), repeat=2):
        for r in range(min(b, d)+1):
            mask = (1 << r)-1
            for W, K in product(all_subspaces(b), all_subspaces(d)):
                # W is the incoming image and K the outgoing kernel.
                # A section on an early bar is x in ker T. A retraction
                # is a functional killing W and taking x to one.
                dot = lambda v, t: (v & t).bit_count() % 2
                early = any(dot(v, x) and all(not dot(v, y) for y in W)
                            for x in range(1 << b) if not x & mask
                            for v in range(1 << b))
                late = any(dot(v, x) and not v & mask
                           for x in K for v in range(1 << d))
                full = any(dot(v, x & mask) and
                           all(not dot(v, y & mask) for y in W)
                           for x in range(1 << b) if x & mask in K
                           for v in range(1 << d))
                no_unused = not (early or late or full)
                zero_kernel = {x for x in range(1 << b) if not x & mask}
                assert no_unused == (zero_kernel <= W and K <= {x & mask for x in W})
                if no_unused:
                    a_in = len(W).bit_length()-1
                    a_out = d - (len(K).bit_length()-1)
                    assert b + d - r <= a_in + a_out
                    viable += 1
                count += 1
    return {'flags': count, 'no_isolated_summand': viable}

if __name__ == '__main__':
    print(json.dumps({'row_alignments': test_row(),
                      'lattice_losses': test_loss(),
                      'jet_matrices': test_jordan(),
                      'vertical': test_vertical()}, indent=2))
