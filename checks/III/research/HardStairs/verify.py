"""Independent finite checks for HardStairs. Run python verify.py from this folder."""
from collections import defaultdict, deque
from itertools import product, permutations, combinations
from random import Random


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def tr(A):
    return [list(row) for row in zip(*A)]


def mul(A, B, p):
    Bt = tr(B)
    return [[sum(x * y for x, y in zip(row, col)) % p for col in Bt] for row in A]


def minus(A, B, p):
    return [[(x - y) % p for x, y in zip(row, col)] for row, col in zip(A, B)]


def block(A, B, C, D):
    return [a + b for a, b in zip(A, B)] + [c + d for c, d in zip(C, D)]


def rank(A, p):
    if not A:
        return 0
    M = [row[:] for row in A]
    r = 0
    for j in range(len(M[0])):
        i = next((i for i in range(r, len(M)) if M[i][j] % p), None)
        if i is None:
            continue
        M[i], M[r] = M[r], M[i]
        inv = pow(M[r][j], -1, p)
        M[r] = [x * inv % p for x in M[r]]
        for i in range(r + 1, len(M)):
            if M[i][j]:
                M[i] = [(x - M[i][j] * y) % p for x, y in zip(M[i], M[r])]
        r += 1
    return r


def check_pair(A, B, p):
    n, d = len(A), len(B)
    I, J = eye(n), eye(d)
    F = block(A, I, minus(J, mul(B, A, p), p), [[-x % p for x in row] for row in B])
    G = block(B, J, minus(I, mul(A, B, p), p), [[-x % p for x in row] for row in A])
    W = eye(n + d)
    assert mul(F, G, p) == W == mul(G, F, p)
    return F, G


def arithmetic():
    rng = Random(4042)
    for p in (2, 3, 5):
        for n in range(1, 8):
            for d in range(1, 6):
                A = [[rng.randrange(p) for _ in range(d)] for _ in range(n)]
                B = [[rng.randrange(p) for _ in range(n)] for _ in range(d)]
                check_pair(A, B, p)
    mats = [[list(a[:2]), list(a[2:])] for a in product(range(2), repeat=4)]
    units = [A for A in mats if rank(A, 2) == 2]
    I = eye(2)
    inv = lambda T: next(Z for Z in units if mul(T, Z, 2) == I)
    count = 0
    for X, Y, Z in product(mats, repeat=3):
        test = [x + z + i for x, z, i in zip(X, Z, I)]
        line = Y + I + [[0, 0], [0, 0]]
        assert (rank(mul(test, line, 2), 2) == 0) == (mul(X, Y, 2) == Z)
        count += int(mul(X, Y, 2) != mul(Y, X, 2))
    assert count > 0
    for X, Y, T in product(mats, mats, units):
        Q = mul(T, Y, 2)
        assert (X == mul(Q, inv(T), 2)) == (mul(X, T, 2) == Q)
    # Two paths around a square in GL_2(F_2).
    for A, B, C, D in product(units, repeat=4):
        top1, top2 = mul(A, B, 2), mul(C, D, 2)
        assert (top1 == top2) == (mul(top1, inv(D), 2) == C)
        if top1 == top2:
            for X in mats:
                Y = mul(mul(inv(A), X, 2), A, 2)
                Z = mul(mul(inv(B), Y, 2), B, 2)
                assert X == mul(mul(top2, Z, 2), inv(top2), 2)
    print("Block completion, ordered incidence and change of basis passed")


def incidence_system():
    # An entire noncommuting block multiplication constraint, including its dummy pivots.
    p, I, O = 5, eye(2), [[0, 0], [0, 0]]
    minus0 = lambda A: minus(O, A, p)
    X = [[0, 1], [2, 3]]
    Y = [[4, 0], [1, 1]]
    Z = mul(X, Y, p)
    assert Z != mul(Y, X, p)
    A, B, tested = [], [], []
    def label(P, pivot, point):
        dummy = [I if j == pivot else O for j in range(3)]
        row, col = (P, dummy) if point else (dummy, P)
        A.extend([[entry for block0 in row for entry in block0[i]] for i in range(2)])
        B.extend([[entry for block0 in col for entry in tr(block0)[i]] for i in range(2)])
        return len(A) // 2 - 1
    def point(P, pivot=2):
        return label(P, pivot, True)
    def line(L, pivot):
        return label(L, pivot, False)
    oneframe = point([I, I, I])
    tested.append((oneframe, line([minus0(I), O, I], 2)))
    tested.append((oneframe, line([O, minus0(I), I], 2)))
    D = line([I, minus0(I), O], 0)
    tested.append((oneframe, D))
    tested.append((point([I, I, O], 0), D))
    def variable(M):
        P, L = point([M, O, I]), line([I, O, minus0(M)], 0)
        Q, H = point([M, M, I]), line([O, I, minus0(M)], 1)
        tested.extend([(P, L), (Q, L), (Q, D), (Q, H)])
        return L, H
    L1, _ = variable(I)
    LX, _ = variable(X)
    _, HY = variable(Y)
    _, HZ = variable(Z)
    tested.append((oneframe, L1))
    P, Q, T = point([I, Y, I]), point([X, Z, I]), line([minus0(Y), I, O], 1)
    tested.extend([(P, L1), (P, HY), (P, T), (Q, LX), (Q, HZ), (Q, T)])
    F, G = check_pair(A, tr(B), p)
    n = len(A)
    for i, j in tested + [(i, i) for i in range(n // 2)]:
        assert all(G[6 + 2*i + a][2*j + b] == 0 for a, b in product(range(2), repeat=2))
    assert len(F) == n + 6
    print("Full block incidence witness passed on", len(F), "scalar slots per side")


def distances(D):
    out = {}
    for source in D:
        d = {source: 0}
        queue = deque([source])
        while queue:
            i = queue.popleft()
            for j in D[i]:
                if j not in d:
                    d[j] = d[i] + 1
                    queue.append(j)
        out[source] = d
    return out


def graph_rectangles(n, edge):
    # Labels 0..n+2 on X and n+3..2(n+3)-1 on Y.
    N = n + 3
    D, C = list(range(n)), list(range(n, N))
    V, U = list(range(N, N + n)), list(range(N + n, 2 * N))
    rect = [(V, C), (C, V), (D, U), (C, U), (U, D + C)]
    for i in range(n):
        rect.append(([D[i]], [V[i]]))
        targets = [D[j] for j in range(n) if i != j and not edge(i, j)]
        if targets:
            rect.append(([V[i]], targets))
    return rect


def subdivide(n, rects, a):
    D = {i: set() for i in range(2 * n)}
    side = [0] * n + [1] * n
    chains = []
    for U, V in rects:
        if a == 1:
            for u in U:
                D[u].update(V)
            continue
        W = list(range(len(D), len(D) + a - 1))
        chains.append(W)
        for j, w in enumerate(W):
            side.append(side[U[0]] ^ ((j + 1) % 2))
            D[w] = {W[j + 1]} if j + 1 < len(W) else set(V)
            if j % 2 == 1:
                D[w].add(W[j - 1])
        for u in U:
            D[u].add(W[0])
    assert all(side[x] != side[y] for x in D for y in D[x])
    return D, side, chains


def subdivision():
    tests = 0
    for n in (3, 4):
        pairs = list(combinations(range(n), 2))
        for flags in product(range(2), repeat=len(pairs)):
            edges = {pair for pair, enabled in zip(pairs, flags) if enabled}
            edge = lambda i, j: (min(i, j), max(i, j)) in edges
            rects = graph_rectangles(n, edge)
            N = n + 3
            base, _, _ = subdivide(N, rects, 1)
            for a in (1, 3, 5):
                D, side, chains = subdivide(N, rects, a)
                d = distances(D)
                assert all(len(s) == len(D) for s in d.values())
                for i, j in product(range(2 * N), repeat=2):
                    if side[i] != side[j]:
                        assert d[i][j] >= a
                        assert (d[i][j] < 3 * a) == (j in base[i])
                V = range(N, N + n)
                hub = set(range(n, N))
                if a != 1:
                    hub.update(chains[0] + chains[1])
                for i, j in product(V, repeat=2):
                    for w in D:
                        if side[w]:
                            continue
                        r = max(d[i][w], d[w][j])
                        if r <= a:
                            assert w < 2 * N
                        if r < 2 * a and (i == j or edge(i - N, j - N)):
                            assert w in hub
                if a >= 3 and len(edges) == 6:
                    matching = [(n + i, N + i + 1) for i in range(3)]
                    matching += [(i + 1, N + n + i) for i in range(3)]
                    matching += [(chains[0][-2], N), (0, chains[0][-1])]
                    for z, ch in enumerate(chains):
                        for x, y in zip(ch[::2], ch[1::2]):
                            if z or y != chains[0][-1]:
                                matching.append((x, y))
                    assert len(matching) * 2 == len(D)
                    assert {x for xy in matching for x in xy} == set(D)
                    assert all(max(d[x][y], d[y][x]) <= 2 * a + 1 for x, y in matching)
                tests += 1
    print(f"Directed subdivision and shortcut checks passed on {tests} graphs")

def rowrank(rows):
    basis = {}
    for row in rows:
        while row:
            j = row.bit_length()
            if j not in basis:
                basis[j] = row
                break
            row ^= basis[j]
    return len(basis)


def rank_repair():
    # Every matrix in M4(F_2), all disjoint row-column minors and diagonal changes.
    count = 0
    for rows in product(range(16), repeat=4):
        def cut(mask):
            return rowrank(row & mask for i, row in enumerate(rows) if (mask >> i) & 1 == 0)
        v = max(cut(mask) for mask in range(16))
        w = max(cut(mask) + cut(mask ^ 15) for mask in (10, 12))
        if v > 0:
            assert v <= w * 4
        else:
            assert all((row & ~(1 << i)) == 0 for i, row in enumerate(rows))
        if v == 1:
            dist = min(rowrank(row ^ (mask & (1 << i)) for i, row in enumerate(rows))
                       for mask in range(16))
            assert dist <= 5 * v
        count += 1
    # At larger sizes check all masks against exact commutator expansion on random data.
    rng = Random(711)
    for l in (1, 2):
        u, r = 1 << l, 1 << (2 * l)
        allbits = (1 << r) - 1
        def comm(rows, mask):
            return [row & (allbits ^ mask if mask >> i & 1 else mask)
                    for i, row in enumerate(rows)]
        group1 = [sum(1 << i for i in range(r) if i // u == j) for j in range(u)]
        group2 = [sum(1 << i for i in range(r) if i % u == j) for j in range(u)]
        for _ in range(300):
            rows = [rng.randrange(1 << r) for i in range(r)]
            mask = rng.randrange(1 << r)
            checks = [0] * r
            for j in range(u):
                choices = sum(group2[b] for b in range(u) if mask >> (j * u + b) & 1)
                choices2 = sum(group1[a] for a in range(u) if mask >> (a * u + j) & 1)
                first = comm(rows, group1[j])
                second = comm(rows, group2[j])
                for i in range(r):
                    checks[i] ^= first[i] & choices
                    if choices2 >> i & 1:
                        checks[i] ^= second[i]
            assert checks == comm(rows, mask)
    print(f"Rank repair checks passed on {count} binary order-four matrices and 600 masks")


def maxmatch(edges):
    chosen = {}
    def dfs(x, seen):
        for y in edges[x]:
            if y not in seen:
                seen.add(y)
                if y not in chosen or dfs(chosen[y], seen):
                    chosen[y] = x
                    return True
        return False
    return sum(dfs(x, set()) for x in edges)


def powers():
    # Field-independent order-three inverse pair from Example 1 of Ren.
    A = [[1, 1, 1], [1, 0, 1], [1, 1, 0]]
    B = [[-1, 1, 1], [1, -1, 0], [1, 0, -1]]
    assert mul(A, B, 101) == eye(3)
    adj = [[j for j in range(3) if A[j][i] and B[i][j]] for i in range(3)]
    out = []
    for h in range(1, 6):
        X = list(product(range(3), repeat=h))
        edges = {x: list(product(*(adj[i] for i in x))) for x in X}
        size = maxmatch(edges)
        upper = sum(sum(i != 0 for i in x) <= h / 2 for x in X)
        upper += sum(sum(i == 0 for i in x) > h / 2 for x in X)
        assert size <= upper and size < len(X)
        out.append((size, len(X)))
    # Exterior powers of the two maps from the triple construction.
    P = (1, 2, 0, 4, 5, 3, 6, 7, 8)
    forward = tuple(range(len(P)))
    for size in range(1, len(P) + 1):
        for U in combinations(forward, size):
            S, sign = U, 1
            for step in (forward, P) * 3:
                vals = tuple(step[i] for i in S)
                sign *= (-1) ** sum(i > j for i, j in combinations(vals, 2))
                S = tuple(sorted(vals))
            assert S == U and sign == 1
    print("Six steps on all exterior powers passed")
    print("Reciprocal matching sizes and orders", out)


def geometry():
    # Periodic coordinate tests on a grid with two tags and bounded range.
    C, length = 3, 11
    nodes = [(i, j, s) for i in range(14) for j in range(4) for s in (0, 1)]
    D = defaultdict(set)
    for x, y in product(nodes, repeat=2):
        if x[2] != y[2] and max(abs(x[k] - y[k]) for k in (0, 1)) <= 1:
            if x[:2] == y[:2] or (sum(x) + 2 * sum(y)) % 3:
                D[x].add(y)
    d = distances(D)
    groups = defaultdict(list)
    for x in nodes:
        groups[(x[0] % length, x[1] % length, x[2])].append(x)
    features = {}
    for x in nodes:
        features[x] = list(x[:2]) + [-x[0], -x[1]] + [
            min(C + 1, min(d[s].get(x, C + 1) for s in S)) for S in groups.values()]
    for x, y in product(nodes, repeat=2):
        cost = max(0, max(j - i for i, j in zip(features[x], features[y])))
        assert min(C + 1, cost) == min(C + 1, d[x].get(y, C + 1))
    print("Periodic anchors passed on", len(nodes) ** 2, "ordered pairs")


def unit_and_list_tests():
    mats = [[list(a[:2]), list(a[2:])] for a in product(range(2), repeat=4)]
    zero = [[0, 0], [0, 0]]
    idem = [X for X in mats if mul(X, X, 2) == X]
    count = 0
    for parts in product(idem, repeat=4):
        if any(mul(X, Y, 2) != zero for X, Y in permutations(parts, 2)):
            continue
        total = zero
        for X in parts:
            total = minus(total, X, 2)
        if total != eye(2):
            continue
        assert 0 < sum(X != zero for X in parts) <= 2
        for subsets in combinations(range(4), 2):
            a, b = subsets
            assert (minus(parts[a], parts[b], 2) != zero) == (parts[a] != zero or parts[b] != zero)
        count += 1
    for p, d in product((2, 3, 5), range(2, 12)):
        for t in range(1, d):
            M = [row[t:] + row[:t] for row in eye(d)]
            assert 2 * rank(minus(M, eye(d), p), p) >= d
    print("Projection lists and regular representation ranks passed", count)



def spare_paths():
    checked = 0
    for n in range(1, 4):
        m, total = n, n + n
        X0 = set(range(n))
        for q in permutations(range(total)):
            inv = {q[i]: i for i in range(total)}
            assert len(inv) == total
            for k in range(1, total + 1):
                choices = list(map(set, combinations(range(total), k)))
                for S, T in product(choices, repeat=2):
                    # p = id by relabelling. Construct all three layers.
                    V = set(sorted(T & X0)[:max(0, k - m)])
                    T1 = (S & X0) | {q[i] for i in V}
                    assert len(T1) <= k
                    T1.update(sorted(set(range(total)) - T1)[:k - len(T1)])
                    S1 = V | set(range(n, n + k - len(V)))
                    assert len(S1) == len(T1) == k
                    assert (S & X0) <= T1
                    assert {q[i] for i in S1 & X0} <= T1
                    assert (S1 & X0) <= T
                    checked += 1
    print("Simultaneous routes through free labels passed", checked)


def order_geometry():
    rng = Random(71144)
    for n in range(2, 23):
        ideals = [[] for _ in range(2 * n)]
        F = [{j for j in range(n) if rng.randrange(n) < 3} for i in range(n)]
        G = [{j for j in range(n) if rng.randrange(n) < 3} for i in range(n)]
        def add(side, optional):
            assert len(optional) == 2 * n
            for i in range(2 * n):
                src = (i // n == side)
                ideal = [(0, 2 if src else 3)]
                if optional[i]:
                    ideal.append((optional[i], 0 if src else 1))
                ideals[i].append(ideal)
        for side, base in enumerate((F, G)):
            classes = []
            for i in range(n):
                for group in classes:
                    if all(base[i].isdisjoint(base[j]) for j in group):
                        group.append(i)
                        break
                else:
                    classes.append([i])
            for group in classes:
                for order in (group, group[::-1]):
                    optional = [0] * (2 * n)
                    for j, i in enumerate(order, start=1):
                        optional[side * n + i] = 3 * j
                        for t in base[i]:
                            assert not optional[(1 - side) * n + t]
                            optional[(1 - side) * n + t] = 3 * j
                    add(side, optional)
        for side, base in enumerate((F, G)):
            for i, j in product(range(n), repeat=2):
                source, target = ideals[side * n + i], ideals[(1 - side) * n + j]
                cost = max(min(max(c-a, d-b) for c, d in T)
                           for S, T in zip(source, target) for a, b in S)
                assert cost == (1 if j in base[i] else 3)
    print("Two-corner masks passed for random patterns of orders 2 through 22")


def rank_cuts():
    rng = Random(751)
    for n in range(2, 31):
        d, L, r = 2, 7, 1
        X = [tuple(rng.randrange(-12, 13) for _ in range(d)) for _ in range(n)]
        Y = [tuple(rng.randrange(-12, 13) for _ in range(d)) for _ in range(n)]
        def mat(U, V):
            return [[rng.randrange(5) * int(all(a <= b + r for a, b in zip(i, j)))
                     for j in U] for i in V]
        F, G = mat(X, Y), mat(Y, X)
        E = rank(minus(mul(F, G, 5), eye(n), 5), 5)
        for shift in product(range(L), repeat=d):
            box = lambda x: tuple((a - b) // L for a, b in zip(x, shift))
            bad = sum(any(not (r <= (a-b) % L < L-r) for a, b in zip(y, shift)) for y in Y)
            F0 = [[F[i][j] * int(box(Y[i]) == box(X[j])) for j in range(n)] for i in range(n)]
            G0 = [[G[i][j] * int(box(X[i]) == box(Y[j])) for j in range(n)] for i in range(n)]
            assert rank(minus(mul(F0, G0, 5), eye(n), 5), 5) <= E + 2 * bad
    print("Rank after cuts passed on 1421 shifted grids")


if __name__ == "__main__":
    arithmetic()
    incidence_system()
    subdivision()
    rank_repair()
    powers()
    geometry()
    unit_and_list_tests()
    spare_paths()
    order_geometry()
    rank_cuts()
    print("All finite tests passed")
