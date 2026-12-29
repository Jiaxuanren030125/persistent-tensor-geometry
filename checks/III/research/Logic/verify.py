"""Finite checks of Logic.tex. Pure standard Python. Run without -O."""
from itertools import product, combinations
from random import Random

rng = Random(310471)
if not __debug__:
    raise SystemExit("Run without Python's -O flag")


def rank(rows, p):
    pivots = {}
    if p == 2:
        for row in rows:
            w = sum((a & 1) << j for j, a in enumerate(row))
            while w:
                j = w.bit_length() - 1
                if j not in pivots:
                    pivots[j] = w
                    break
                w ^= pivots[j]
    else:
        for row in rows:
            w = [a % p for a in row]
            for j in range(len(w)):
                if w[j]:
                    if j not in pivots:
                        c = pow(w[j], -1, p)
                        pivots[j] = [a * c % p for a in w]
                        break
                    c, v = w[j], pivots[j]
                    for t in range(j, len(w)):
                        w[t] = (w[t] - c * v[t]) % p
    return len(pivots)


def sat_pencil(clauses):
    """Entries are letters 0,1,2. Group 0 contributes x, others contribute z_i."""
    r = max(abs(v) for clause in clauses for v in clause)
    dim = 1
    eqs = []

    def fresh():
        nonlocal dim
        t = dim
        dim += 1
        return t

    for i in range(1, r + 1):
        y = fresh()
        eqs += [([y], i, 0), ([y], i, y)]
    for clause in clauses:
        v = 0
        for literal in clause:
            w = fresh()
            if literal > 0:
                u = fresh()
                eqs += [([v, u], 0, 0), ([w, u], literal, u)]
            else:
                eqs.append(([w], -literal, v))
            v = w
        eqs.append(([v], 0, 0))
    pair = []
    for b in [0, 1]:
        groups = [[[0] * dim for _ in range(r * dim + len(eqs) + 1)]
                  for _ in range(r + 1)]
        for i in range(1, r + 1):
            for j in range(dim):
                row = (i-1) * dim + j
                groups[0][row][j] = groups[i][row][j] = 1
        for row, (indices, i, pos) in enumerate(eqs, r * dim):
            for j in indices:
                groups[0][row][j] = 1
            if i:
                groups[i][row][pos] = 2
        groups[0][-1][0] = b
        pair.append(groups)
    return pair


def evaluate(groups, coeff):
    """coeff[i] = gamma_i,beta_i. Zeros also simulate removed groups."""
    return [[(0, *coeff[i])[x] for i, group in enumerate(groups) for x in group[j]]
            for j in range(len(groups[0]))]


def check_pencils():
    examples = [
        [(1, 1, 1)],
        [(-1, -1, -1)],
        [(1, 1, 1), (-1, -1, -1)],
        [(1, 2, 2), (-1, -1, 2), (1, -2, -2)],
        [(1, 2, 2), (-1, -1, 2), (1, -2, -2), (-1, -1, -2)]
    ]
    checks = 0
    for clauses in examples:
        pair = sat_pencil(clauses)
        r = len(pair[0]) - 1
        for p in [2, 3, 5]:
            if p == 5 and r > 1:
                continue
            for labels in product(range(p), repeat=1 + 2*r):
                delta, *rest = labels
                coeff = [(delta, 0)] + list(zip(rest[::2], rest[1::2]))
                difference = rank(evaluate(pair[1], coeff), p) - rank(evaluate(pair[0], coeff), p)
                active = all(c for c, _ in coeff)
                expected = False
                if active:
                    assignment = [b * pow(g, -1, p) % p for g, b in coeff]
                    expected = all(x in (0, 1) for x in assignment) and all(
                        any(bool(assignment[abs(lit)]) == (lit > 0) for lit in clause)
                        for clause in clauses)
                assert difference == int(expected), (clauses, p, coeff, difference, expected)
                checks += 1
    print("All hidden pencil coefficient choices passed", checks)


def pad(block):
    """Construct the two auxiliary blocks using the letter table directly."""
    width = len(block[0])
    eye = [[1 if i == j else 2 if (i+1) % 3 == j else 0 for j in range(3)]
           for i in range(3)]
    result = [row + eye[0] + [0]*3 for row in block]
    result += [[0]*width + row + [0]*3 for row in eye]
    result += [[row[0]]*width + [0]*3 + row for row in eye]
    for row in result + list(zip(*result)):
        assert set(row) == {0, 1, 2}
    return result


def fork(hidden, repeats):
    groups = [pad(block) for block in hidden]
    primary = [[letter for group in groups for letter in group[i] for _ in range(repeats)]
               for i in range(len(groups[0])) for _ in range(repeats)]
    coltypes = [("X", i) for i, group in enumerate(groups) for _ in range(repeats*len(group[0]))]
    auxiliary = [[1 if j == i-1 else 2 if j == i else 0 for _, j in coltypes]
                 for i in range(1, len(groups))]
    return primary, auxiliary, coltypes


def fork_signature(f):
    a, b, _ = f
    return [len(a), len(a[0]), len(b), rank(a, 3), rank(b, 3), rank(a+b, 3)]


def extension_array(f, root):
    """All enlarged atomic records, independently of which classes were sampled before."""
    a, b, xtypes = f
    Y = ("Y", 0)
    d, e = ("a", 0), ("b", 0)
    types = [d, e] + [("Z", i) for i in range(len(b))] + [Y]*len(a) + xtypes
    nr = 2 + len(b)
    nx = nr + len(a)
    count = len(types)
    result = []
    for i in range(count):
        row = []
        for j in range(count):
            triple = (root, i, j)
            mark = 0
            # The sorts and positions determine which ternary permutation could hold.
            if len(set(triple)) == 3:
                u, v, w = sorted(triple)
                if u == 0 and nr <= v < nx <= w:
                    mark = a[v-nr][w-nx]
                if u == 1 and 2 <= v < nr and nx <= w:
                    mark = b[v-2][w-nx]
            row.append((types[i], types[j], root == i, root == j, i == j, mark))
        result.append(row)
    return result, types


def check_forks():
    probes = 0
    sat = [(1, 1, 1)]
    unsat = [(1, 1, 1), (-1, -1, -1)]
    for p in (2, 3):
        for clauses in [sat, unsat]:
            pair = [fork(g, p) for g in sat_pencil(clauses)]
            assert fork_signature(pair[0]) == fork_signature(pair[1])
            raw = sat_pencil(clauses)[0]
            colsize = len(raw[0][0])
            firstdata = (len(raw)-1)*colsize
            final = len(raw[0]) - 1
            a0, a1 = pair[0][0], pair[1][0]
            select = (0, 1, firstdata, firstdata+1)
            witness = [(sum(a0[p*i][j] for i in select) - a0[p*(final+1)][j]) % 3
                       for j in range(len(a0[0]))]
            assert witness == [int(j < p) for j in range(len(witness))]
            for i in range(len(a0)):
                assert [(x + int(i//p == final)*w) % 3
                        for x, w in zip(a0[i], witness)] == a1[i]
            for bit in [0, 1]:
                out = []
                for a, _, colors in pair:
                    z = [[int(letter == 1) + bit * int(letter == 2)
                          for letter, (_, col) in zip(row, colors)] for row in a]
                    out.append(rank(z, p))
                assert out[1] - out[0] == int(clauses == sat and bit == 1)
            if clauses == sat:
                continue
            aa, types = extension_array(pair[0], 0)
            roots = [types.index(c) for c in dict.fromkeys(types)]
            for rt in roots:
                rt2 = rng.choice([i for i, t in enumerate(types) if t == types[rt]])
                left = aa if rt == 0 else extension_array(pair[0], rt)[0]
                right = extension_array(pair[1], rt2)[0]
                keys = sorted(set(x for row in left for x in row))
                assert set(keys) == {x for row in right for x in row}
                for repeat in range(10 if p == 2 else 4):
                    colors = dict((c, rng.randrange(p)) for c in keys)
                    if repeat % 2 == 0:
                        for i, c in enumerate(keys):
                            s, t, si, tj, equal, label = c
                            if equal and s[0] in ["X", "Y"] and not si:
                                generic = (s, t, False, False, False, 0)
                                colors[c] = colors[generic]
                    lr = rank(([colors[x] for x in row] for row in left), p)
                    rr = rank(([colors[x] for x in row] for row in right), p)
                    assert lr == rr, (p, rt, rt2, lr, rr)
                    probes += 1
    print("Fork presentations passed, sampled full extension ranks", probes)

def check_graphs():
    n = 17
    samples = []
    for step in (8, 7):
        jumps = {1, n-1, step, n-step}
        adjacency = [[int((j-i) % n in jumps) for j in range(n)] for i in range(n)]
        profile = [rank([[a * (i == j) + b * adjacency[i][j] + c for j in range(n)]
                         for i in range(n)], p)
                   for p in (2, 3) for a, b, c in product(range(p), repeat=3)]
        polynomial = [[sum(x*y for x, y in zip(adjacency[i], adjacency[j]))
                      + adjacency[i][j] + (i == j) for j in range(n)] for i in range(n)]
        samples.append((profile, rank(polynomial, 2)))
    assert samples[0][0] == samples[1][0]
    assert [a[1] for a in samples] == [9, 17]
    print("Connected circulants of order 17, all 35 ranks equal, quadratic ranks 9 and 17")


def companion(coeff, p):
    n = len(coeff)
    return [[(-coeff[i]) % p if j == n-1 else int(i == j+1)
             for j in range(n)] for i in range(n)]


def probe_columns(f, ci, p):
    """Return the transpose of the probe on the four arms with scalar column vectors ci."""
    d = len(f)
    F = companion(f, p)
    for i, vectors in enumerate(ci):
        for v in vectors:
            for j in range(d):
                basis = [int(t == j) for t in range(d)]
                zero = [0]*d
                col = [F[t][j] for t in range(d)]
                b = [basis+zero, zero+basis, basis+basis, basis+col][i]
                yield [x*y % p for x in v for y in b]


def optimal_coeff(g, p):
    d = len(g)
    D = companion(g, p)
    I = [[int(i == j) for i in range(d)] for j in range(d)]
    zero = [0]*d
    return [[v+zero for v in I], [zero+v for v in I], [v+v for v in I],
            [I[j] + [D[i][j] for i in range(d)] for j in range(d)]]


def check_probes():
    for p, irreducibles in [(2, [(1, 1, 0), (1, 0, 1)]),
                             (3, [(1, 0), (2, 1), (2, 2)])]:
        for target in irreducibles:
            d = len(target)
            ci = optimal_coeff(target, p)
            for f in irreducibles:
                image = rank(probe_columns(f, ci, p), p)
                assert image == 4*d*d - d * (f == target), (f, target, image)
    # All choices of four subspaces over F2 in a 3-dimensional output index space.
    # 3 is below the 6-output threshold for degree-three parameters.
    vectors = list(product(range(2), repeat=3))[1:]
    spaces = {}
    for n in range(4):
        for basis in combinations(vectors, n):
            if rank(basis, 2) != n:
                continue
            key = tuple(v for v in vectors if rank([*basis, v], 2) == n)
            spaces[key] = basis
    assert len(spaces) == 16
    # Cache four-arm contributions as bit masks to enable exhaustive enumeration.
    def masks(f):
        return [[tuple(sum(x << j for j, x in enumerate(row))
                       for row in probe_columns(f, [b if i == g else [] for i in range(4)], 2))
                 for b in spaces.values()] for g in range(4)]

    def rank_masks(columns):
        piv = {}
        for block in columns:
            for z in block:
                while z:
                    j = z.bit_length()
                    if j not in piv:
                        piv[j] = z
                        break
                    z ^= piv[j]
        return len(piv)
    left, right = masks((1, 1, 0)), masks((1, 0, 1))
    trials = 0
    for combo in product(range(16), repeat=4):
        assert rank_masks(left[i][s] for i, s in enumerate(combo)) == rank_masks(
            right[i][s] for i, s in enumerate(combo))
        trials += 1
    print("Companion selectors passed, equal-rank subspace quadruples", trials)



def check_frequency_conditions():
    """A separate H=2 test over GF(2^10). All pairs of nonzero frequencies."""
    # t^10+t^3+1 has a primitive root, checked by enumeration.
    table = []
    v = 1
    for _ in range(1023):
        table.append(v)
        v <<= 1
        if v >= 1024:
            v ^= 1033
    assert len(set(table)) == 1023 and v == 1
    logarithm = {x: i for i, x in enumerate(table)}

    def mul(x, y):
        return table[(logarithm[x] + logarithm[y]) % 1023] if x and y else 0

    # c1 on {0,1}x{0,1} and c2 on {2,3}x{5,6}, in Z/31 x Z/11.
    def values(i, j):
        a = mul(1 ^ table[33*i], 1 ^ table[93*j])
        return a, mul(a, table[(2*33*i + 5*93*j) % 1023])
    checks = 0
    for i, j in product(range(31), range(11)):
        a, b = values(i, j)
        if not i or not j:
            assert a == b == 0
            continue
        monomials = [1, a, b, mul(a, a), mul(a, b), mul(b, b)]
        assert rank([[x >> t & 1 for t in range(10)] for x in monomials], 2) == 6
        for args in [(i % 30+1, j), (i, j % 10+1)]:
            c, d = values(*args)
            assert mul(a, d) != mul(b, c)
        checks += 1
    print("Degree-two Fourier, marginal and spanning checks passed", checks)


def check_regularization():
    def second_block():
        h = [[0] * 7 for _ in range(7)]
        for col in range(4):
            start, letter = col % 2, col // 2+1
            for row in [start, start+1]:
                h[row][col+3] = h[col+3][row] = letter
            h[col+3][col+3] = 1
            h[col+3][(col+1) % 4 + 3] = 2
        return h
    first = [[1, 2, 0], [0, 1, 2], [2, 0, 1]]
    second = second_block()
    for h in sat_pencil([(1, 2, 2), (-1, -1, 2)]):
        for i, block in enumerate(h):
            m = len(block) + 2*len(h) + 1
            n = len(block[0]) + 3
            entries = [[0]*n for _ in range(m)]
            for j, row in enumerate(block):
                entries[j][:len(row)] = row
            for c in [1, 2]:
                entries[len(block)+2*i+c-1][n+c-4] = c
            full = [row + first[0] + [0]*7 for row in entries]
            full += [[0]*n + row + [0]*7 for row in first]
            full += [[row[3]] * n + [0]*3 + row for row in second]
            assert all(set(v) == {0, 1, 2} for v in full + list(zip(*full)))
            for v in full + list(zip(*full)):
                for c in (1, 2):
                    assert int(v[-7] == c) - int(v[-6] == c) + int(v[-5] == c) == 0
            for j in range(m):
                for t in range(n):
                    assert full[j][t] == entries[j][t]
                    assert full[m+5][t] == 0 and full[j][n+5] == 0
    print("Seven-position margins, private blocks and exceptional supports passed")


def check_background():
    """Test the projection and Schur step with two orders and two complementary halves."""
    def dot(x, y):
        return sum(a*b for a, b in zip(x, y)) % 2

    def transpose(x):
        return list(zip(*x))

    def matrix(m, n):
        return [[rng.randrange(2) for _ in range(n)] for _ in range(m)]

    def kernel2(B):
        basis = []
        for x in product(range(2), repeat=2):
            if all(not dot(row, x) for row in B) and rank(basis+[x], 2) > len(basis):
                basis.append(x)
        return basis

    char = [[1, 1, 0, 0, 1, 1], [0, 0, 1, 1, 1, 1]]
    pairs = list(product(range(6), repeat=2))
    chars = [[x[i]*y[j] for x, y in product(char, repeat=2)] for i, j in pairs]
    assert rank(chars, 2) == 4
    assert all(not dot(x, y) for x, y in product(transpose(chars), repeat=2))
    indices = list(product(range(2), range(2), range(36)))
    for _ in range(24):
        B = [matrix(2, 2) for _ in range(2)]
        coeff = [[[[matrix(2, 2) for _ in range(2)] for _ in range(2)]
                  for _ in range(2)] for _ in range(2)]
        M = [matrix(8, 8), matrix(8, 8)]
        bg = []
        both = []
        for s, o, i in indices:
            x, y = pairs[i]
            base = []
            pert = []
            for t, r, j in indices:
                u, v = pairs[j]
                A = coeff[s][o][t][r]
                entry = A[0][0]
                change = 0
                if s == t:
                    entry ^= (x == u) * A[0][1] ^ (y == v) * A[1][0] ^ (i == j)*B[s][o][r]
                else:
                    for a in range(4):
                        change ^= chars[i][a]*dot(M[s][4*o+a][4*r:4*r+4], chars[j])
                base.append(entry)
                pert.append(entry ^ change)
            bg.append(base)
            both.append(pert)
        residual = 0
        for i in range(2):
            left = kernel2(transpose(B[i]))
            right = kernel2(B[1-i])
            effective = [[sum(lo[u]*ro[v]*M[i][4*u+a][4*v+b]
                              for u, v in product(range(2), repeat=2)) % 2
                          for ro in right for b in range(4)]
                         for lo in left for a in range(4)]
            residual += rank(effective, 2)
        assert rank(both, 2) == rank(bg, 2) + residual
    print("Random two-order background elimination checks passed", 24)



def check_bilinear_transform():
    """Exhaust every order-two binary tuple (I,A) and all 256 binary coefficient pairs."""
    # Bit positions 2*i+j encode the entries of a 2x2 matrix.
    def mul(a, b):
        return sum((sum((a >> (2*i+k) & 1) * (b >> (2*k+j) & 1)
                        for k in range(2)) & 1) << (i*2+j)
                   for i, j in product(range(2), repeat=2))

    checked = 0
    for a in range(16):
        hist = [0] * 256
        for x, y in product(range(16), repeat=2):
            hist[mul(x, y) + 16*mul(mul(x, a), y)] += 1
        for bit in [1 << i for i in range(8)]:
            for at in range(256):
                if not at & bit:
                    u, v = hist[at], hist[at + bit]
                    hist[at], hist[at+bit] = u+v, u-v
        for i, j in product(range(16), repeat=2):
            # Tensor with ordinary coordinate first and sample coordinate last.
            rho = rank([[(((r == t) * (i >> (2*s+u))) ^
                          ((a >> (2*r+t) & 1) * (j >> (2*s+u)))) & 1
                         for t, u in product(range(2), repeat=2)]
                        for r, s in product(range(2), repeat=2)], 2)
            assert hist[i + 16*j] == 2**(8-rho)
            checked += 1
    print("Binary Fourier coefficients of the sampled matrix table", checked)


def check_strict_chain():
    """All two-step chains of 2x2 maps over F2, including their long arrows."""
    def mat(a):
        return [[a >> (2*i+j) & 1 for j in range(2)] for i in range(2)]

    def mul(a, b):
        return [[sum(x*y for x, y in zip(row, col)) % 2 for col in zip(*b)] for row in a]

    def signature(a, b, c):
        return (rank(a, 2), rank(b, 2), rank(c, 2))

    # The three ordinary ranks classify this chain. Check that the effective
    # multiplicities retain every one of those tests, including zero endpoints.
    groups = {}
    for i, j in product(range(16), repeat=2):
        a, b = mat(i), mat(j)
        c = mul(b, a)
        ra = rank(a+c, 2)
        rb = rank([x+y for x, y in zip(c, b)], 2)
        pred = (ra, rb, rank(c, 2) if ra and rb else 0)
        key = signature(a, b, c)
        assert pred == key
        groups[key] = groups.get(key, 0) + 1
    print("Binary length-two chains checked", sum(groups.values()), "rank types", len(groups))

if __name__ == "__main__":
    check_pencils()
    check_forks()
    check_graphs()
    check_probes()
    check_frequency_conditions()
    check_regularization()
    check_background()
    check_bilinear_transform()
    check_strict_chain()

