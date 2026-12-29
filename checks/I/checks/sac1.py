"""Independent finite-field checks for the four-arm calculation in notes/SAC1.md.

Python 3.10+, standard library. No downloads or writes. Print the report as JSON.
Matrix ranks are computed by elimination, without a Smith or a Jordan routine.
The exhaustive portion for probes quotients out the row operations on each arm.
"""

from itertools import permutations, product
from collections import Counter
import json
import random


def require(condition, *data):
    if not condition:
        raise ValueError(data)


def rank(mat, p):
    basis = {}
    if p == 2:
        for row in mat:
            entries = row.items() if isinstance(row, dict) else enumerate(row)
            row = sum(1 << i for i, val in entries if val & 1)
            while row:
                j = row.bit_length() - 1
                if j not in basis:
                    basis[j] = row
                    break
                row ^= basis[j]
        return len(basis)
    for row in mat:
        entries = row.items() if isinstance(row, dict) else enumerate(row)
        v = {i: a % p for i, a in entries if a % p}
        while v:
            j = min(v)
            if j not in basis:
                a = pow(v[j], -1, p)
                basis[j] = {i: b*a % p for i, b in v.items()}
                break
            a = v[j]
            for i, b in basis[j].items():
                c = (v.get(i, 0) - a*b) % p
                if c:
                    v[i] = c
                else:
                    v.pop(i, None)
    return len(basis)


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def kron_rows(A, B):
    for x in A:
        for y in B:
            yield [a*b for a in x for b in y]


def difference(A, B):
    return [[a-b for a, b in zip(x, y, strict=True)] for x, y in zip(A, B, strict=True)]


def arrows(T):
    I = eye(len(T))
    Z = [[0]*len(T) for _ in T]
    return [[[*x, *y] for x, y in zip(X, Y, strict=True)]
            for X, Y in ((I, Z), (Z, I), (I, I), (I, T))]


def companion(p, e):
    # Multiplication by t on k[t]/f^e. Choose f=t^2+t+1 over F2, t-2 otherwise.
    coeff = [1]
    for _ in range(e):
        f = [1, 1, 1] if p == 2 else [-2, 1]
        nxt = [0]*(len(coeff) + len(f) - 1)
        for i, x in enumerate(coeff):
            for j, y in enumerate(f):
                nxt[i+j] = (nxt[i+j] + x*y) % p
        coeff = nxt
    n = len(coeff) - 1
    return [[int(i == j+1) for j in range(n-1)] + [-coeff[i] % p] for i in range(n)]


def operator(p, parts):
    blocks = [companion(p, e) for e in parts]
    n = sum(map(len, blocks))
    ans = [[0]*n for _ in range(n)]
    a = 0
    for block in blocks:
        for i, row in enumerate(block):
            ans[a+i][a:a+len(block)] = row
        a += len(block)
    return ans


def joint(T, U, p):
    A, B = arrows(T), arrows(U)
    rows = (row for x, y in zip(A, B, strict=True) for row in kron_rows(x, y))
    return 4*len(T)*len(U) - rank(rows, p)


def centralizer(T, p):
    n = len(T)
    I = eye(n)
    trans = list(zip(*T))
    return n*n - rank(difference(kron_rows(T, I), kron_rows(I, trans)), p)


def powers_and_bias():
    results = {}
    for p in [2, 3, 5]:
        stats = Counter()
        for a, b, c, d in product(range(p), repeat=4):
            T = [[a, b], [c, d]]
            if rank(T, p) < 2 or rank(difference(T, eye(2)), p) < 2:
                continue
            A = arrows(T)
            e = joint(T, T, p)
            require(e == centralizer(T, p), p, T)
            squares = [list(kron_rows(q, q)) for q in A]
            for j in range(4):
                require(rank((row for i, block in enumerate(squares) if i != j for row in block), p) == 12, p, T, j)
            require(rank((row for q, square in zip(A, squares) for row in kron_rows(q, square)), p) == 32, p, T)
            stats[e] += 1
        # Direct counting of biased evaluations for two different F5 inputs.
        results[p] = dict(sorted(stats.items()))
    bias_tests = []
    for T in ([[2, 0], [0, 2]], [[2, 1], [0, 2]], [[2, 0], [0, 3]]):
        A = arrows(T)
        masks = []
        for v in product(range(5), repeat=4):
            mask = 0
            for i, Q in enumerate(A):
                if any(sum(a*b for a, b in zip(row, v)) % 5 for row in Q):
                    mask |= 1 << i
            masks.append(mask)
        count = sum(1 for u in masks for v in masks if not (u & v))
        require(count == 2*5**4 - 1, T, count)
        bias_tests.append({"T": T, "rank": 16-joint(T, T, 5), "bias": [count, 5**8]})
    return results, bias_tests


def binary_spaces(c):
    # Generate all subspaces of F2^c by closure under adding one vector.
    seen = {frozenset({0}): ()}
    pending = list(seen)
    while pending:
        U = pending.pop()
        for v in range(1, 1 << c):
            if v not in U:
                V = U | frozenset(u ^ v for u in U)
                if V not in seen:
                    seen[V] = seen[U] + (v,)
                    pending.append(V)
    return list(seen.values())


def bitrank(blocks):
    basis = {}
    for block in blocks:
        for v in block:
            while v:
                j = v.bit_length() - 1
                if j not in basis:
                    basis[j] = v
                    break
                v ^= basis[j]
    return len(basis)


def exhaustive_binary():
    # A=(1,1), B=(2), f=t^2+t+1. The threshold is 4 center sources.
    T, U = operator(2, (1, 1)), operator(2, (2,))
    report = []
    for c in [1, 2, 3]:
        spaces = binary_spaces(c)

        def tables(T):
            out = []
            for q in arrows(T):
                blocks = []
                for basis in spaces:
                    C = [[(v >> j) & 1 for j in range(c)] for v in basis]
                    blocks.append([sum((a & 1) << j for j, a in enumerate(row)) for row in kron_rows(C, q)])
                out.append(blocks)
            return out

        A, B = tables(T), tables(U)
        counts = Counter()
        for indices in product(range(len(spaces)), repeat=4):
            x = bitrank(blocks[i] for blocks, i in zip(A, indices))
            y = bitrank(blocks[i] for blocks, i in zip(B, indices))
            require(x == y, c, indices, x, y)
            counts[x] += 1
        report.append(dict(center_sources=c, subspaces=len(spaces), checks=sum(counts.values()),
                           common_rank_counts=dict(sorted(counts.items()))))
    C = companion(2, 1)
    vals = [joint(M, C, 2) for M in [T, U]]
    require(vals == [4, 2], vals)
    return report, {"center_sources": 4, "targets_per_arm": 2, "nullities": vals}


def shape(x):
    if min(x) < 0:
        return -1
    active = [i for i in range(1, 5) if i <= x[0] and 5-i <= x[1]]
    if len(active) > 1:
        return -1
    return active[0] if active else 0


def shifted(points, delta):
    return [(x+delta[0], y+delta[1]) for x, y in points]


def kernel_rank(T, p, src, tgt, coeff, delta):
    # Two ordinary ranks on the full sample matrix. T stands for multiplication
    # by the polynomial variable here; shift denotes the transition on sources.
    n = len(T)
    ar = arrows(T)
    start = list(map(shape, src))
    source_dims = {i: (2*n if i == 0 else n if i > 0 else 0) for i in range(-1, 5)}
    dims = [source_dims[i] for i in start]
    width = sum(dims)
    matrices = {0: eye(2*n), 1: eye(n)}

    def make(targets, scalars):
        for pt, row in zip(targets, scalars, strict=True):
            typ = shape(pt)
            block = [[0]*width for _ in range(source_dims[typ])]
            offset = 0
            for j, a in enumerate(row):
                z = start[j]
                if a:
                    require(src[j][0] <= pt[0] and src[j][1] <= pt[1], "bad offset", src[j], pt)
                if a and dims[j] and block:
                    require(z == 0 or z == typ, "bad arrow", z, typ)
                    op = ar[typ-1] if z == 0 and typ else matrices[int(z > 0)]
                    for u, rr in enumerate(op):
                        block[u][offset:offset+dims[j]] = [a*v for v in rr]
                offset += dims[j]
            yield from block

    L = list(make(tgt, coeff))
    shift = list(make(shifted(src, delta), eye(len(src))))
    return rank(L + shift, p) - rank(L, p)


def smallest_kernel_witness(T, p, C, nu):
    h = len(C)
    n = len(T)
    I = eye(h)
    src = [(0, 1)]*h + [(1, 0)]*h
    tgt = [(1, 4)]*h + [(4, 1)]*h
    coeff = [z+z for z in I] + [a+b for a, b in zip(difference(I, C), I)]
    # Every pair of cells between consecutive critical values 0, 1, 2, 3.
    barcode = [(0, 2, nu), (0, 3, 2*n*h-nu), (1, 2, 2*n*h-nu), (1, 3, nu)]
    row = []
    for x in (-1, 0, 1, 2, 3):
        for y in range(x, 4):
            observed = kernel_rank(T, p, shifted(src, (x, x)), shifted(tgt, (x, x)), coeff, (y-x, y-x))
            predicted = sum(m for a, b, m in barcode if a <= x and y < b)
            require(observed == predicted, p, h, x, y, observed, predicted)
            if (x, y) == (0, 2):
                row.append(observed)
    return row[0]


def kernel_tests():
    rng = random.Random(617011)
    stats = {}
    for p in [2, 3, 5]:
        h = 4 if p == 2 else 2
        T, U = operator(p, (1, 3)), operator(p, (2, 2))
        state = Counter()
        for case in range(240):
            small = rng.randrange(1, 2*h)
            large = rng.randrange(2*h, 3*h+1)
            c, r = (small, large) if case % 2 else (large, small)
            src = rng.choices([(0, 1), (1, 0), (0, 0), (1, 1), (2, 1), (1, 2), (2, 0),
                               (0, 2), (1, 4), (4, 1), (3, 2), (2, 3)], k=c)
            tgt = rng.choices([(1, 4), (4, 1), (2, 3), (3, 2), (1, 1), (2, 2),
                               (1, 2), (2, 1), (3, 1), (1, 3)], k=r)
            delta = rng.choice([(2, 2), (1, 1), (0, 2), (2, 0), (1, 2), (2, 1)])
            coeff = [[rng.randrange(p) if i <= a and j <= b else 0 for i, j in src] for a, b in tgt]
            x, y = (kernel_rank(M, p, src, tgt, coeff, delta) for M in [T, U])
            require(x == y, "kernel table differed", p, case, c, r, x, y)
            state["small_source" if case % 2 else "small_target"] += 1
            state["nonzero"] += int(x != 0)
        stats[p] = dict(state)
    return stats


def irreducible_power(p, f, e):
    poly = [1]
    for _ in range(e):
        data = [0]*(len(poly)+len(f)-1)
        for i, x in enumerate(poly):
            for j, y in enumerate(f):
                data[i+j] = (data[i+j]+x*y) % p
        poly = data
    n = len(poly)-1
    return [[int(i == j+1) for j in range(n-1)]+[-poly[i] % p] for i in range(n)]


def binary_paired(parts, m):
    blocks = [irreducible_power(2, [1, 1, 0, 1], e) for e in parts]
    blocks.append(irreducible_power(2, [1, 0, 1, 1], m))
    n = sum(map(len, blocks))
    result = [[0]*n for _ in range(n)]
    a = 0
    for block in blocks:
        for i, row in enumerate(block):
            result[a+i][a:a+len(block)] = row
        a += len(block)
    return result


def tensor_rows(P, Q, direct=1, exchange=0):
    """Sparse rows of (P tensor Q) (direct I + exchange swap)."""
    m = len(P[0])
    require(m == len(Q[0]), "source sizes")
    rows_P = [[(i, x) for i, x in enumerate(row) if x] for row in P]
    rows_Q = [[(i, x) for i, x in enumerate(row) if x] for row in Q]
    for X in rows_P:
        for Y in rows_Q:
            row = {}
            for i, a in X:
                for j, b in Y:
                    if direct:
                        row[i*m+j] = row.get(i*m+j, 0) + direct*a*b
                    if exchange:
                        row[j*m+i] = row.get(j*m+i, 0) + exchange*a*b
            yield row


def crossed_rank(T, p):
    q1, q2, q3, q4 = arrows(T)
    n = len(T)
    def combined(include_last):
        yield from tensor_rows(q1, q4, exchange=1)
        yield from tensor_rows(q3, q3)
        if include_last:
            yield from tensor_rows(q2, q2)
    first = rank(combined(False), p)
    both = rank(combined(True), p)
    require(first == 2*n*n, "wrong initial rank", n, p, first)
    return both - first


def permuted_ranks(T, p):
    q = arrows(T)
    squares = [list(tensor_rows(R, R)) for R in q]
    ncols = 4*len(T)**2
    def one(order):
        rows = [row for i, j in enumerate(order) for row in tensor_rows(q[i], q[j])]
        base = rank(rows, p)
        for j, square in enumerate(squares):
            # Kernel transition to arm j vanishes for a fixed point,
            # and is injective otherwise.
            expected = base if order[j] == j else ncols
            require(rank(rows+square, p) == expected, "permuted arrow", p, order, j)
        return ncols - base
    return [one(order) for order in permutations(range(4))]


def one_source_one_target():
    # For the case in section 6.5 involving four distinct arm labels,
    # try every ordering and every nonzero pair of coefficients.
    counts = Counter()
    for p in [2, 3, 5]:
        pairs = [(1, 1), (2,)] if p == 2 else [(1, 3), (2, 2)]
        for parts in pairs:
            T = operator(p, parts)
            for b, d, i, j in permutations(arrows(T)):
                shift = list(tensor_rows(i, j))
                for u, v in product(range(p), repeat=2):
                    if not (u or v):
                        continue
                    sample = list(tensor_rows(b, d, u, v))
                    require(rank(sample + shift, p) == 2*len(T)**2, p, parts, u, v)
                    counts[p] += 1
    return dict(counts)


def crossed_tests():
    out = []
    for p, D in [(2, 1), (3, 1), (3, 2), (5, 1), (5, 2)]:
        if p == 2:
            l, r = (D+4, D+1, D+1), (D+3, D+3, D)
            T, U = (binary_paired(row, D+1) for row in [l, r])
            E = 30*D+39
            expected = [3*(3*D+3), 3*(3*D+2)]
        else:
            l, r = (D+5, D+2, D+1), (D+4, D+4, D)
            T, U = (operator(p, row) for row in [l, r])
            E = 9*D+16
            expected = [(E+sum(x % 2 for x in row))//2 for row in [l, r]]
        n = len(T)
        require(len(U) == n, p, D, "bad size")
        require(all(centralizer(M, p) == E for M in [T, U]), p, D, "E")
        observed = [crossed_rank(M, p) for M in [T, U]]
        require(observed == [n*n-a for a in expected], p, D, observed, expected)
        result = dict(p=p, D=D, n=n, E=E, crossed_kernel_rank_0_to_2=observed)
        if p != 2:
            a, b = permuted_ranks(T, p), permuted_ranks(U, p)
            require(a == b and set(a) <= {E, 0}, p, D, a, b)
            result["pure_permuted_nullity_counts"] = dict(Counter(a))
        out.append(result)
    return out


def crossed_bias_tests():
    # Direct pairs of independent inputs, including zero vectors.
    result = []
    for p in [2, 3, 5]:
        T = companion(p, 1 if p == 2 else 2)
        n = len(T)
        def apply(q, x):
            return tuple(sum(a*b for a, b in zip(row, x)) % p for row in q)
        Q = arrows(T)
        vals = [tuple(apply(q, x) for q in Q) for x in product(range(p), repeat=2*n)]
        count = 0
        for a, b, c, d in vals:
            for u, v, w, z in vals:
                if (any(b) and any(v)) or (any(c) and any(w)):
                    continue
                if all((a[i]*z[j]+u[i]*d[j]) % p == 0 for i in range(n) for j in range(n)):
                    count += 1
        s = n-rank(difference(T, [[2*a for a in row] for row in eye(n)]), p)
        require(count == 2*p**(2*n)-1 + 2*(p**s-1)*(p-1), p, count, s)
        result.append(dict(p=p, n=n, s=s, numerator=count, denominator=p**(4*n)))
    return result


def partition_tests():
    tests = []
    for p in [2, 3, 5]:
        d = 2 if p == 2 else 1
        for D in [1, 2]:
            for same, left, right in [
                    (False, (D, D+2), (D+1, D+1)),
                    (True, (D+4, D+1, D+1), (D+3, D+3, D))]:
                T, U = operator(p, left), operator(p, right)
                vals = []
                for M, parts in [(T, left), (U, right)]:
                    q = arrows(M)
                    for i in range(4):
                        for j in range(i):
                            require(rank(q[i]+q[j], p) == 2*len(M), p, parts, i, j)
                    e = joint(M, M, p)
                    require(e == d*sum(min(a, b) for a in parts for b in parts), p, parts, e)
                    require(e == centralizer(M, p), p, parts)
                    vals.append(e)
                require((vals[0] == vals[1]) == same, p, D, same)
                pair = []
                for j in range(1, D+2):
                    C = companion(p, j)
                    result = [joint(M, C, p) for M in [T, U]]
                    require(result == [d*sum(min(j, a) for a in parts) for parts in [left, right]], result)
                    require((result[0] != result[1]) == (j == D+1), p, D, j)
                    pair.append(result)
                C = companion(p, D+1)
                sharp = [smallest_kernel_witness(M, p, C, nu) for M, nu in zip([T, U], pair[-1])]
                require(sharp[0] != sharp[1], "sharp probe did not separate", p, D)
                tests.append(dict(p=p, parts=[left, right], n=len(T), E=vals, mixed_nullities=pair,
                                  sharp_sources_targets=2*len(C), kernel_rank_0_to_2=sharp))
    return tests


def full_block_tests():
    # Arbitrary center->center, arm->arm, center->arm blocks, bounded in
    # one selected arm. In other arms there need be no such bound.
    rng = random.Random(612728)
    stats = Counter()
    for p in [2, 3, 5]:
        d = 2 if p == 2 else 1
        T, U = operator(p, (1, 3)), operator(p, (2, 2))
        n = len(T)
        for limit in range(4):
            for _ in range(100):
                center_in = rng.randrange(1, 5*d+2)
                center_out = rng.randrange(3)
                arm_in = [rng.randrange(3) for i in range(4)]
                arm_out = [rng.randrange(4*d+1) for i in range(4)]
                arm_out[limit] = rng.randrange(2*d)

                def rand(rows, cols):
                    return [[rng.randrange(p) for _ in range(cols)] for _ in range(rows)]

                P = rand(center_out, center_in)
                D = [rand(t, s) for s, t in zip(arm_in, arm_out)]
                C = [rand(t, center_in) for t in arm_out]

                def evaluate(M):
                    rows = [row + [0]*(n*sum(arm_in)) for row in kron_rows(P, eye(2*n))]
                    for i, q in enumerate(arrows(M)):
                        for a, b in zip(kron_rows(C[i], q), kron_rows(D[i], eye(n)), strict=True):
                            rows.append(a + [0]*(n*sum(arm_in[:i])) + b + [0]*(n*sum(arm_in[i+1:])))
                    return rank(rows, p)

                x, y = evaluate(T), evaluate(U)
                require(x == y, p, limit, x, y)
                stats[p] += 1
    return dict(stats)


if __name__ == '__main__':
    powers, bias = powers_and_bias()
    exhaustive, boundary = exhaustive_binary()
    print(json.dumps(dict(two_dimensional_E_frequencies=powers, bias_examples=bias,
                          binary_probes=exhaustive, binary_first_witness=boundary,
                          partitions=partition_tests(), random_full_blocks=full_block_tests(),
                          random_kernel_blocks=kernel_tests(), crossed=crossed_tests(),
                          crossed_bias=crossed_bias_tests(), one_source_one_target=one_source_one_target()),
                     indent=2))
