"""Finite regression checks for PlaneBoxes. Python 3.10+, standard library only.
All coordinates and matrix calculations are integral. This is not a proof of hardness.
"""
from collections import Counter, defaultdict, deque
from itertools import combinations, permutations, product
from math import isqrt, prod

if not __debug__:
    raise SystemExit("Run without -O to keep the assertions.")

L = 16
I = range(3)
E = range(4)
ROOTS = [tuple((h == i) - (h == j) for h in E) for i, j in permutations(E, 2)]
SMALL = [v for v in product(range(4), repeat=4) if 1 <= sum(v) <= 3]


def point(c, *first, layer=-2):
    x, y, z = first
    return (6 * L * c + x, y, z, layer - 6 * L * c - x - y - z)


def cyclic(c, i, t, u, v, layer=-2):
    a = [t, u, v]
    return point(c, *(a[-i:] + a[:-i]), layer=layer)


def clause(c):
    p, z = {}, {}
    p['U'] = point(c, 0, 0, 0)
    z['C'] = point(c, 0, 0, 0, layer=0)
    for i in I:
        p['a', i] = cyclic(c, i, -1, 0, 0)
        p['b', i] = cyclic(c, i, -2, -1, 0, layer=-3)
        p['r', i] = cyclic(c, i, -2, 1, 1)
        p['V', i] = cyclic(c, i, -1, -1, 1)
        z['D', i] = cyclic(c, i, -1, 1, 1, layer=0)
        z['T', i] = cyclic(c, i, 0, 0, 1, layer=0)
    return p, z


def straight(path, axis, target):
    """Append one coordinate segment in the first three coordinates, lifted to sum -2."""
    while path[-1][axis] != target:
        p = list(path[-1])
        d = 1 if p[axis] < target else -1
        p[axis] += d
        p[3] -= d
        path.append(tuple(p))


def arm(end):
    c, i, kind = end
    offset = 6 * L * c
    if kind == 'r':
        return [cyclic(c, i, -t, t-1, 1) for t in range(2, (2 if i == 0 else 1)*L+1)]
    path = [cyclic(c, i, -t, 0, 0) for t in range(3, (3 if i == 2 else 1)*L+1)]
    if i != 0:
        straight(path, 0, offset + (-L//2 if i == 1 else 2*L))
    return path


def induced(raw):
    """Unweighted shortest path in the graph on the regular points of one wire."""
    source, target = raw[0], raw[-1]
    candidates = set(raw)
    assert len(candidates) == len(raw)
    parent = {source: None}
    queue = deque([source])
    while target not in parent:
        p = queue.popleft()
        for d in ROOTS:
            q = tuple(a + b for a, b in zip(p, d))
            if q in candidates and q not in parent:
                parent[q] = p
                queue.append(q)
    result = []
    while target is not None:
        result.append(target)
        target = parent[target]
    return result[::-1]


def path_points(s, t, idx, rows):
    a, b = arm(s), arm(t)
    h = (4+idx)*L
    for path in (a, b):
        straight(path, 2, h)
        straight(path, 1, 4*L)
    straight(a, 0, b[-1][0])
    points = induced(a[:-1] + b[::-1])
    for end in (s, t):
        c, i, kind = end
        if end == t:
            points.reverse()
        if kind == 'a':
            points[:0] = [rows[c][0][k, i] for k in ('a', 'b')]
        if end == t:
            points.reverse()
    return points


def setup(formula, doubled=False):
    occ = defaultdict(list)
    rows = [clause(c) for c in range(len(formula))]
    for c, row in enumerate(formula):
        assert len(row) == 3 and all(row)
        for i, lit in enumerate(row):
            occ[abs(lit)].append((c, i, lit > 0))
    wires = []
    for cycle in occ.values():
        if doubled:
            assert formula[:len(formula)//2] == formula[len(formula)//2:]
            half = len(cycle)//2
            cycle = [x for pair in zip(cycle[:half], cycle[half:]) for x in pair]
        for (c, i, pos), (d, j, pos2) in zip(cycle, cycle[1:] + cycle[:1]):
            # Also test the simple one-occurrence cycle without duplication.
            assert c != d or len(cycle) == 1
            s = c, i, 'r' if pos else 'a'
            t = d, j, 'a' if pos2 else 'r'
            pts = path_points(s, t, len(wires) + 1, rows)
            edges = [tuple(map(max, p, q)) for p, q in zip(pts, pts[1:])]
            assert all(sum(z) == -1 for z in edges)
            wires.append((s, t, pts, edges))
    allp = [p for s, t, path, edges in wires for p in path]
    allz = [z for s, t, path, edges in wires for z in edges]
    for p, z in rows:
        allp += [p['U']] + [p['V', i] for i in I]
        allz += list(z.values())
    assert len(set(allp)) == len(allp) == len(allz) == len(set(allz))
    assert set(map(sum, allp)) == {-3, -2} and set(map(sum, allz)) == {-1, 0}
    return rows, wires, set(allp), set(allz)


def masks(P, Z, full):
    A, B = {}, {}
    high = 2*max(max(map(abs, v)) for v in P | Z)+1
    T = 2*high+10
    boxes = {p: tuple(2*u+high+int(i >= 2)*T for i, u in enumerate(p)) for p in P}
    for z in Z:
        A[z] = {p for d in SMALL if (p := tuple(a-1+b for a, b in zip(z, d))) in P}
        B[z] = {p for d in SMALL if (p := tuple(a-b for a, b in zip(z, d))) in P}
        if full:
            # Check both masks on actual rectangles by birth and upper faces.
            col_a, col_b = set(), set()
            b = tuple(2*u-1+high+int(i >= 2)*T for i, u in enumerate(z))
            for p, a in boxes.items():
                assert all(a[i]+2 < b[i+2] and b[i]+2 < a[i+2] for i in (0, 1))
                diff = [u-v for u, v in zip(a, b)]
                assert all(d % 2 for d in diff)
                if min(diff) >= -1:  # equivalent at shifts 1 and 2
                    col_a.add(p)
                if max(diff) <= 1:
                    col_b.add(p)
            assert A[z] == col_a and B[z] == col_b
    for M in (A, B):
        count = defaultdict(int)
        for s in M.values():
            assert len(s) <= 30
            for p in s:
                count[p] += 1
        assert max(count.values()) <= 30
    return A, B


def supports(rows, wires, A, B):
    hall = set()
    for p, z in rows:
        y = z['C']
        hall.add(y)
        assert B[y] == {p['U'], *(p[k, i] for k in ('a', 'b') for i in I)}
        assert A[y] == {p[k, i] for k in ('a', 'V') for i in I}
        for i in I:
            y = z['D', i]
            hall.add(y)
            assert B[y] == {p['a', i], p['r', i], p['V', i], p['V', (i-1) % 3]}
            assert A[y] == {p['a', i], p['r', i], p['U']}
            y = z['T', i]
            assert {p['a', i], p['V', i], p['U']} <= A[y] & B[y]
    for s, t, path, edges in wires:
        hall.update(edges)
        outside = {}
        for end, y in ((s, edges[0]), (t, edges[-1])):
            c, i, kind = end
            if kind == 'a':
                outside[y] = rows[c][0]['b', (i-1) % 3]
        for p, q, y in zip(path, path[1:], edges):
            want = {p, q}
            assert want <= A[y]
            assert not (set(outside.values()) & A[y])
            if y in outside:
                want.add(outside[y])
            assert B[y] == want
    neighbors = {p for z in hall for p in A[z] & B[z]}
    assert len(hall)-len(neighbors) == len(rows)


def inverse_check(A, B, P, Z):
    assert set(A) == set(B) == Z
    # A is stored by row and B by column. Check AB and BA over the integers.
    br, ac = defaultdict(dict), defaultdict(dict)
    for z in Z:
        for p, x in A[z].items():
            ac[p][z] = x
        for p, x in B[z].items():
            br[p][z] = x
    assert set(ac) == set(br) == P
    for M, N in ((A, br), (br, A)):
        for x in M:
            result = defaultdict(int)
            for k, u in M[x].items():
                for y, v in N[k].items():
                    result[y] += u*v
            assert {k: v for k, v in result.items() if v} == {x: 1}


def witness(formula, val, rows, wires, P, Z, mask_a, mask_b, match=False, keep=None):
    A, B = {}, {}

    def pair(z, p):
        A[z] = B[z] = {p: 1}

    for (c, i, k), t, path, edges in wires:
        # The first endpoint is the right endpoint. It is occupied by a wire
        # exactly when the variable is true, independent of literal sign.
        offset = 0 if val[abs(formula[c][i])] else 1
        for z, p in zip(edges, path[offset:]):
            pair(z, p)
    for c, (row, (p, z)) in enumerate(zip(formula, rows)):
        chosen = None
        for i, lit in enumerate(row):
            yes = val[abs(lit)] == (lit > 0)
            pair(z['D', i], p['a' if yes else 'r', i])
            pair(z['T', i], p['V', i])
            if yes and chosen is None:
                chosen = i
        if keep is not None and c not in keep:
            P, Z = P - {p['U']}, Z - {z['C']}
            continue
        if match:
            pair(z['C'], p['U'])
            continue
        assert chosen is not None
        i = chosen
        a, u, v = p['a', i], p['U'], p['V', i]
        C, D, T = z['C'], z['D', i], z['T', i]
        A[C], B[C] = {a: 1, v: -1}, {a: 1, u: 1}
        A[D], B[D] = {a: 1, u: -1}, {a: 1, v: 1}
        A[T], B[T] = {a: -1, u: 1, v: 1}, {a: 1, u: 1, v: 1}
    inverse_check(A, B, P, Z)
    if match:
        assert all(A[z] == B[z] and len(A[z]) == 1 for z in Z)
        assert max(abs(2*u-2*t+1) for z in Z for x in A[z] for u, t in zip(x, z)) == 3
    else:
        assert all(set(A[z]) <= mask_a[z] and set(B[z]) <= mask_b[z] for z in Z)


def balanced(P, Z):
    # Work on a small nonempty sublist to check all proper projections.
    p = sorted(tuple(2*a for a in v) for v in P)[:13]
    q = sorted(tuple(2*a-1 for a in v) for v in Z)[:13]
    gap = 2*max(max(map(abs, u)) for u in p+q)+4
    result = [[], []]
    for s in product((0, 1), repeat=4):
        for side, pts in enumerate((p, q)):
            result[(sum(s)+side) % 2].extend(
                tuple(a+gap*b for a,b in zip(v,s)) for v in pts)
    for keep in product((0, 1), repeat=4):
        projections = [Counter(tuple(t for t,b in zip(v,keep) if b) for v in pts)
                       for pts in result]
        assert (projections[0] == projections[1]) == (sum(keep) < 4)


def order_three():
    # Exhaust the classification of inverse supports over two small fields.
    options = list(permutations(I))
    def minor(matrix, i, j):
        a,b = sorted(set(I)-{i})
        c,d = sorted(set(I)-{j})
        return (-1)**(i+j)*(matrix[3*a+c]*matrix[3*b+d]-matrix[3*a+d]*matrix[3*b+c])
    for p in (2, 3):
        count = blocks = 0
        for M in product(range(p), repeat=9):
            cofactor = [minor(M, i, j) for i in I for j in I]
            if sum(M[j]*cofactor[j] for j in I) % p == 0:
                continue
            count += 1
            a = {(i,j) for i,j in product(I, repeat=2) if M[3*i+j]}
            # Store the inverse transposed so that mutual support is intersection.
            bt = {(i,j) for i,j in product(I, repeat=2) if cofactor[3*i+j] % p}
            if any(all((i,perm[i]) in a & bt for i in I) for perm in options):
                continue
            blocks += 1
            assert any(all((i,j) in a for i in I) for j in I)
            assert any(all((i,j) in bt for j in I) for i in I)
            assert len(a) == len(bt) == 7
            assert any(a == set(product(I, repeat=2)) - {(C,U),(D,V)}
                       and bt == set(product(I, repeat=2)) - {(C,V),(D,U)}
                       for C,D,T in options for x,U,V in options)
        assert count == (p**3-1)*(p**3-p)*(p**3-p**2)
        print(f"F{p}, {count} invertible triples, {blocks} without mutual matching")


def rank_six():
    # Independently check the cyclic word argument and all 6! matching costs.
    words = {w for w in set(permutations((0,0,1,1,2,2))) if
             all(len({w[i], w[(i+1) % 6], w[(i+2) % 6]}) < 3 for i in range(6))}
    assert len(words) == 12
    assert all(any(all(w[i] == w[(i+1)%6] for i in range(j,6,2))
                   for j in (0,1)) for w in words)

    def cyc(a, b, c):
        return [(a,b,c), (c,a,b), (b,c,a)]

    X = cyc(4,-2,-6) + [(-2,-2,-2)]*2 + [(0,0,0)]
    Y = cyc(-1,1,-5) + cyc(1,-3,-3)
    A = [[1,0,0,1,0,0], [0,1,0,0,1,0], [0,0,1,-1,-1,1],
         [1,0,-1,1,1,-1], [-1,1,0,-1,0,0], [0,-1,1,0,-1,0]]
    B = [[0,0,1,1,0,0], [1,0,0,0,1,0], [0,1,0,0,0,1],
         [1,0,-1,-1,0,0], [-1,1,0,0,-1,0], [0,0,0,-1,-1,-1]]
    n = range(6)
    d = {}
    for i,j in product(n, repeat=2):
        assert sum(A[i][k]*B[k][j] for k in n) == (i == j)
        assert sum(B[i][k]*A[k][j] for k in n) == (i == j)
        diff = [a-b for a,b in zip(X[i],Y[j])]
        assert not A[j][i] or min(diff) >= -3
        assert not B[i][j] or max(diff) <= 3
        d[i,j] = max(map(abs, diff))
    assert min(d[0,j] for j in n) == 3
    assert min(max(d[i,p[i]] for i in n) for p in permutations(n)) == 5
    print("Three dimensions, 12 cyclic words and rank-six distances 3 and 5")


def four_scores():
    # Regression for the score optimizer. Check sample target approximations
    # by rational enclosures, without simulating the asymptotic grid search.
    den = 2**384
    def scores(v):
        t = [den//2**(20*(2**i)) + (2**i)*v[i]
             - (0 if i == 0 else 2**(i-1)*v[i-1]) for i in E]
        w = sorted((prod(t[i] if flag else den for i,flag in enumerate(bits))
                    for bits in product((0,1), repeat=4)), reverse=True)
        S = sum(x*x for x in w)
        bounds = []
        for K in (2,4,8,16,32):
            j, rem = 0, S
            while j < len(w) and (K-j)*w[j]*w[j] > rem:
                rem -= w[j]*w[j]
                j += 1
            assert j == min(K-1,16)
            a = sum(w[:j]) + isqrt((K-j)*rem)
            bounds.append((a*a, (a+1)**2, S*K))
        lo, hi, d = bounds[4]
        x, y, z = bounds[3]
        assert 2*lo*z <= y*d and 2*hi*z >= x*d
        return bounds[:4]
    base = scores([0]*4)
    p, z = clause(0)
    targets = [tuple(2*a+4 for a in x) for x in p.values()]
    targets += [tuple(2*a+3 for a in y) for y in z.values()] + [(9,9,9,9)]
    for v in targets:
        for b, (u,w,d), (x,y,q) in zip(v, scores(v), base):
            assert 100*(den*(u*q-y*d)-b*d*q) >= -d*q
            assert 100*(den*(w*q-x*d)-b*d*q) <= d*q
    print(f"Four dimer scores, {len(targets)} targets checked by integer square roots")


def disk():
    # Check the flag condition, comparable labels, and the sublevel components.
    faces, label = set(), {}
    boxes = [(0,2,3,7), (2,1,5,4), (1,2,7,3)]
    for i,(a,b,c,d) in enumerate(boxes):
        o, r, p, q = ('o',i), ('o',i+1), ('p',i), ('p',i+1)
        t, u, w, h = ('t',i), ('u',i), ('w',i), ('h',i)
        for v in (o,r,p,q):
            label[v] = (0,0)
        label[t], label[u], label[w], label[h] = (a,b), (a,d), (c,b), (c,d)
        faces.update(map(frozenset, [(o,r,p),(r,p,q),(o,r,w),
                                    (h,o,w),(h,w,t),(h,t,u),(h,u,o)]))
    edges = {frozenset(pair) for f in faces for pair in combinations(f,2)}
    def le(x,y):
        return all(a <= b for a,b in zip(x,y))
    assert max(sum(v in e for e in edges) for v in label) == 8
    assert all(le(label[u],label[v]) or le(label[v],label[u]) for u,v in edges)
    for k in (3,4):
        for w in combinations(label,k):
            if all(frozenset(p) in edges for p in combinations(w,2)):
                assert frozenset(w) in faces
    for x,y in product(range(-1,9),repeat=2):
        V = {v for v in label if le(label[v], (x,y))}
        adj = {v:set() for v in V}
        for e in edges:
            if e <= V:
                a,b = e
                adj[a].add(b)
                adj[b].add(a)
        leaves = {('t',i) for i,(a,b,c,d) in enumerate(boxes) if a<=x<c and b<=y<d}
        assert {v for v in V if not adj[v]} == leaves
        if V:
            comp = {('o',0)}
            for _ in V:
                comp |= {w for v in comp for w in adj[v]}
            assert comp == V-leaves
        euler = len(V)-sum(e<=V for e in edges)+sum(f<=V for f in faces)
        assert euler == bool(V)+len(leaves)
    print("Triangulated disk, degree eight, 100 sublevels")


def check(formula, full=False, doubled=False):
    if doubled:
        formula = formula*2
    rows, wires, P, Z = setup(formula, doubled)
    A, B = masks(P, Z, full)
    if full:
        balanced(P, Z)
    supports(rows, wires, A, B)
    variables = sorted({abs(lit) for row in formula for lit in row})
    solutions = set()
    for bits in product((False, True), repeat=len(variables)):
        val = dict(zip(variables, bits))
        good = {c for c, row in enumerate(formula)
                if any(val[abs(x)] == (x > 0) for x in row)}
        if len(good) == len(formula):
            solutions.add(bits)
            witness(formula, val, rows, wires, P, Z, A, B)
        if doubled:
            for flags in product((0, 1), repeat=len(formula)):
                keep = {c for c, flag in enumerate(flags) if flag}
                if keep <= good:
                    witness(formula, val, rows, wires, P, Z, A, B, keep=keep)
        if not any(bits):
            witness(formula, val, rows, wires, P, Z, A, B, match=True)
    # Enumerate admissible endpoint claims independently for small instances.
    if len(wires) <= 12:
        allowed = set()
        for choices in product((0, 1), repeat=len(wires)):
            claimed = {w[k] for k, w in zip(choices, wires)}
            if len({(c, i) for c, i, kind in claimed}) < len(wires):
                continue
            if not all(any((c, i, 'a') in claimed for i in I) for c in range(len(rows))):
                continue
            result = {}
            for c, i, kind in claimed:
                lit = formula[c][i]
                truth = (kind == 'a') == (lit > 0)
                assert result.setdefault(abs(lit), truth) == truth
            allowed.add(tuple(result[v] for v in variables))
        assert allowed == solutions
    print(f"{len(rows)} clauses, order {len(P)}, {len(solutions)} satisfying valuations,"
          f" max A row {max(map(len,A.values()))}, max B column {max(map(len,B.values()))}")


if __name__ == '__main__':
    order_three()
    rank_six()
    four_scores()
    disk()
    check([(1, -2, 3)], full=True)
    check([(1, -2, 3), (2, -3, -1)])
    check([(1, 1, 1), (-1, -1, -1)], doubled=True)
    check([(1, 1, 2), (-1, -1, -2)], doubled=True)
    check([(1, -2, 3), (-3, 2, -1), (4, -5, 1), (3, 4, 5)])
    all_signs = [(x, 2*y, 3*z) for x, y, z in product((-1, 1), repeat=3)]
    check(all_signs[:-1])
    check(all_signs)

