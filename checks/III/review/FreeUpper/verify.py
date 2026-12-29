"""Exact finite checks for the rank-eleven and rank-twelve bounds and the rank-thirteen cycle test in REPORT.md.

Run with Python 3.10+ and assertions enabled. Use --all for the extended checks.
No external packages, floating-point arithmetic, random search, inverse matrix guesses or field samples.
All edges are written (source, target). Even and odd positions are the two
selected sides. Integer certificates are substituted into the original
equations before a branch is accepted.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Run without -O")

# ---- Scalar difference bounds, in units of one third of the shift ----

SCALE = 32
INF = 10**9
AXES = range(3)
V = range(12)
BASE = frozenset(range(6))
SIX = tuple("".join(x * 2 for x in p) for p in permutations("012"))
SIX += tuple(s[1:] + s[0] for s in SIX)
TWINS = ("001122", "002211", "011220", "022110")
stats = Counter()


def free(n=12):
    assert n < SCALE
    return tuple(tuple(tuple(0 if i == j else INF for j in range(n))
                       for i in range(n)) for a in AXES)


def tighten(F, a, i, j, b, strict=False):
    """Add x[j,a] - x[i,a] <= b (or < b), maintaining shortest paths."""
    if F is None:
        return None
    M = F[a]
    w = SCALE * b - int(strict)
    if M[i][j] <= w:
        return F
    if M[j][i] + w < 0:
        return None
    new = []
    for row in M:
        if row[i] == INF or row[i] + w >= row[j]:
            new.append(row)
            continue
        d = row[i] + w
        new.append(tuple(min(c, d + e) if e < INF else c
                         for c, e in zip(row, M[j])))
    return F[:a] + (tuple(new),) + F[a + 1:]


def path(F, vertices, labels):
    assert len(vertices) == len(labels) + 1
    for i, j, b in zip(vertices, vertices[1:], labels):
        assert (i-j) % 2 == 1
        for a in AXES:
            F = tighten(F, a, i, j, -5 if a == int(b) else 3, a == int(b))
            if F is None:
                return None
    return F


def possible(F, i, j, t):
    return all(M[j][i] >= -SCALE * t for M in F)


def remaining(F):
    """Unresolved opposite-side pairs and the possible signed witnesses."""
    result = []
    for i in (i for i in V if i%2):
        for j in (j for j in V if not j%2):
            if any(min(M[i][j], M[j][i]) < -5*SCALE for M in F):
                continue
            choices = [(a, x, y) for x, y in ((i, j), (j, i)) for a in AXES
                       if F[a][y][x] > 5*SCALE]
            result.append(choices)
    return result


def branch(F, unresolved):
    assert unresolved
    for a, x, y in min(unresolved, key=len):
        H = tighten(F, a, x, y, -5, True)
        assert H is not None
        yield H


def graphs(F):
    G = frozenset((i, j) for i in V for j in V
                  if (i-j) % 2 and possible(F, i, j, 3))
    K = frozenset((i, j) for i in V for j in V
                  if (i-j) % 2 == 0 and possible(F, i, j, 6))
    return G, K


def length_three(F):
    return frozenset((i, j) for i in V for j in V
                     if (i-j) % 2 and possible(F, i, j, 9))


def six_cycles(G):
    def extend(c):
        if len(c) == 6:
            if (c[-1], c[0]) in G:
                yield c
            return
        for j in V:
            if j > c[0] and j not in c and (c[-1], j) in G:
                yield from extend(c + (j,))
    for i in V:
        yield from extend((i,))


def two_steps(G):
    return frozenset((i, j) for i, h in G for m, j in G if h == m)


def reach(G):
    reached = BASE
    while True:
        extra = {j for i, j in G if i in reached} - reached
        if not extra:
            return reached
        reached = reached | extra


# ---- Integer weights with zero sum around all rectangles ----

def rectangles(K):
    for i, j in sorted(K):
        for s, t in sorted(K):
            if i < s and j < t and (i, t) in K and (s, j) in K:
                yield ((i, j), (s, t), (i, t), (s, j))


def weights(K, tests):
    """Seek an integral solution with each test sum one. Failure only
    triggers further subdivision. Acceptance rechecks the original system.
    """
    boxes = tuple(rectangles(K))
    rows = [({e: 1}, 0) for e in sorted(K) if e[0] == e[1]]
    rows += [({a: 1, b: 1, c: -1, d: -1}, 0) for a, b, c, d in boxes]
    rows += [({e: 1 for e in t}, 1) for t in tests]
    pivots = {}
    for row, value in rows:
        while used := (row.keys() & pivots.keys()):
            i = min(used)
            r, d = pivots[i]
            a = row.pop(i)
            for j, b in r.items():
                row[j] = row.get(j, 0) - a*b
                if not row[j]:
                    del row[j]
            value -= a*d
        if not row:
            if value:
                return False
            continue
        p = [i for i in row if abs(row[i]) == 1]
        if not p:
            return False
        i = min(p)
        sign = row.pop(i)
        pivots[i] = ({j: sign*v for j, v in row.items()}, sign*value)
    f = dict.fromkeys(K, 0)
    for p, (r, d) in reversed(tuple(pivots.items())):
        f[p] = d - sum(v*f[j] for j, v in r.items())
    assert all(f[i, i] == 0 for i in V if (i, i) in K)
    assert all(f[a]+f[b] == f[c]+f[d] for a, b, c, d in boxes)
    assert all(sum(f[e] for e in t) == 1 for t in tests)
    return True


@lru_cache(maxsize=20000)
def homogeneous(K, T):
    assert T <= K
    return weights(K, tuple((e,) for e in sorted(T)))


def isolated(K, T):
    bad = {e for box in rectangles(K) for e in box}
    return sorted(T - bad)


def no_unmarked_walk(G, M):
    # Repeatedly delete terminal states in the directed graph of edges.
    states = G
    while states:
        new = frozenset((i, j) for i, j in states
                        if any(j == h and (i, k) not in M for h, k in states))
        if new == states:
            return False
        states = new
    return True


def no_cross(K, Z, source_mark, target_mark, default_source=True):
    i, j = source_mark
    h, l = target_mark
    if (i, l) not in Z:
        return True
    if default_source:
        return not any((i, x) in Z and x != l for a, x in K if a == h)
    return not any((x, l) in Z and x != i for x, b in K if b == j)


@lru_cache(maxsize=20000)
def full_test(G, K, Z):
    T = two_steps(G) & K
    for side in (0, 1):
        A = frozenset(e for e in K if e[0] % 2 == side)
        if homogeneous(A, T & A):
            return "weight"
    for e, f in combinations(isolated(K, T), 2):
        if (e[0]-f[0]) % 2 == 0:
            continue
        if not all(no_cross(K, Z, a, b) for a, b in ((e, f), (f, e))):
            continue
        if any((i, h) in G and (h, j) in G and (j, l) in G
               for (i, j), (h, l) in ((e, f), (f, e))):
            continue
        if no_unmarked_walk(G, (e, f)):
            return "erase"
    return None


# ---- Case I. A simple twelve-cycle ----

def canonical(w):
    names = []
    for u in (w, w[::-1]):
        for j in V:
            table = {}
            names.append("".join(str(table.setdefault(c, len(table)))
                                 for c in u[j:] + u[:j]))
    return min(names)


def twelve_words():
    forms = set()
    def extend(w):
        if len(w) == 12:
            if all(len({w[j-2], w[j-1], w[j]}) < 3 for j in V):
                stats["twelve labelled words"] += 1
                forms.add(canonical(w))
            return
        for c in "012":
            if w.count(c) < 4 and len(set(w[-2:] + c)) < 3:
                extend(w+c)
    extend("")
    return sorted(forms)


def twelve():
    for w in twelve_words():
        def may(i, j, t):
            word = (w+w)[i:i+(j-i) % 12]
            a = min(word.count(b) for b in "012")
            assert a < 4
            return 3*len(word) - 8*a - 4 < t
        G = frozenset((i, j) for i in V for j in V
                      if (i-j) % 2 and may(i, j, 3))
        K = frozenset((i, j) for i in V for j in V
                      if (i-j) % 2 == 0 and may(i, j, 6))
        Z = frozenset((i, j) for i in V for j in V
                      if (i-j) % 2 and may(i, j, 9))
        result = full_test(G, K, Z)
        assert result, w
        stats["twelve " + result] += 1


# ---- Case II. Two disjoint six-cycles and no simple twelve-cycle ----

@lru_cache(maxsize=20000)
def triangular(K, Z, earlier, same_orientation):
    """The only edges between cycles go from earlier to later."""
    A = frozenset((i, j) for i, j in K if i//6 == j//6 or j//6 == earlier)
    T = frozenset((i, (i+2) % 6 + 6*(i//6)) for i in V)
    assert T <= A
    if same_orientation:
        E = frozenset(e for e in A if e[0] % 2 == 0)
        return homogeneous(E, T & E)
    for e, f in combinations(isolated(A, T), 2):
        if (e[0]-f[0]) % 2 == 0 or e[0]//6 == f[0]//6:
            continue
        if e[0]//6 == earlier:
            e, f = f, e
        # Only the later-to-earlier quadratic term matters.
        if any(no_cross(A, Z, e, f, default) for default in (True, False)):
            return True
    return False


@lru_cache(maxsize=20000)
def cyclic_part(G, word):
    """All arrows of an actual strongly connected graph occur on a
    simple six-cycle consistent with both prescribed label words.
    """
    active = set()
    for c in six_cycles(G):
        if any(all(v[t] == word[i] for t, i in enumerate(c)
                   if i//6 == c[(t+1) % 6]//6) for v in SIX):
            active.update(zip(c, c[1:] + c[:1]))
    return frozenset(active)


def has_both(G):
    return any(i < 6 <= j for i, j in G) and any(j < 6 <= i for i, j in G)


def twins(F, w):
    unknown = remaining(F)
    if any(not choices for choices in unknown):
        stats["twins impossible"] += 1
        return
    G, K = graphs(F)
    Z = length_three(F)
    good = True
    for earlier in ({i//6 for i, j in G if i//6 != j//6} or {0}):
        if not triangular(K, Z, earlier, w[1] == "0"):
            good = False
            break
    if good and has_both(G):
        for offset in (0, 2, 4):
            H = frozenset((i, j) for i, j in G
                          if ((j-i) - offset*(j//6-i//6)) % 6 == 1)
            H = cyclic_part(H, "001122" + w)
            if has_both(H) and not full_test(H, K, Z):
                good = False
                break
    if good:
        stats["twins " + w] += 1
        return
    assert unknown, ("disjoint", w, G, K)
    for H in branch(F, unknown):
        twins(H, w)


# ---- Case III. Common vertex, irregular middle ----

@lru_cache(maxsize=20000)
def charge(K, cycles):
    tests = tuple(tuple((v, c[(i+2) % 6]) for i, v in enumerate(c))
                  for c in cycles)
    assert all(set(test) <= K for test in tests)
    return weights(K, tests)


def irregular(F, unclassified, roles=(), tails=None):
    unknown = remaining(F)
    if any(not choices for choices in unknown):
        stats["irregular impossible"] += 1
        return
    G, K = graphs(F)
    src = reach(G) - {i for i, t in roles if t in ("in", "off")}
    tgt = reach(frozenset((j, i) for i, j in G)) - {
        i for i, t in roles if t in ("out", "off")}
    K = frozenset((i, j) for i, j in K if i in src and j in tgt)
    cycles = tuple(c for c in six_cycles(G) if set(c) & BASE
                   and all((v, c[(i+2) % 6]) in K for i, v in enumerate(c)))
    if charge(K, cycles):
        stats["irregular charged"] += 1
        return
    if unclassified:
        v = min(unclassified)
        for t in ("in", "out", "off"):
            irregular(F, unclassified-{v}, roles+((v, t),))
        for c in cycles:
            if v not in c:
                continue
            for w in SIX:
                H = path(F, c+c[:1], w)
                if H is not None:
                    irregular(H, unclassified-set(c), roles)
        return
    if tails is None:
        tails = tuple((v, t) for v, t in roles if t != "off")
    if tails:
        v, t = tails[0]
        for i, j in sorted(G):
            if ((t == "out" and j == v and i in src) or
                    (t == "in" and i == v and j in tgt)):
                for b in "012":
                    H = path(F, (i, j), b)
                    if H is not None:
                        irregular(H, unclassified, roles, tails[1:])
        return
    assert unknown, ("irregular", roles, G, K, cycles)
    for H in branch(F, unknown):
        irregular(H, unclassified, roles, tails)


def paths(base):
    for a in AXES:
        base = tighten(base, a, 1, 6, 3 if a == 0 else 5)
    # First contact with the fixed six-cycle, before appending a final
    # Q_j -> P_j step when the first point of contact is Q_j.
    for r in (4, 5, 6):
        for end in {4: (0,), 5: (1,), 6: (0, 2, 4)}[r]:
            words = {4: ("2110",), 5: ("20011", "21100"),
                     6: map("".join, product("012", repeat=6))}[r]
            for w in words:
                F = path(base, tuple(range(6, 6+r))+(end,), w)
                if F is None:
                    continue
                for a, b in product((1, 2), AXES):
                    H = tighten(tighten(F, a, 1, 6, 1), b, 1, 6, -5, True)
                    if H is not None and all(remaining(H)):
                        stats[f"first contact {r}"] += 1
                        irregular(H, frozenset(range(6+r, 12)))


def eleven():
    twelve()
    base = path(free(), (0, 1, 2, 3, 4, 5, 0), "001122")
    for w in TWINS:
        twins(path(base, (6, 7, 8, 9, 10, 11, 6), w), w)
    paths(base)
    for k, n in sorted(stats.items()):
        print(k, n)
    print("Rank 11 PASS", flush=True)

# ---- Rank twelve. One more selected vertex ----

def select_extra(x):
    global V
    assert x in (12, 13)
    # Leave slot 12 unused if a seventh vertex on the odd side is needed.
    V = tuple(range(12)) + (x,)


def contact12():
    for x in (12, 13):
        select_extra(x)
        base = path(free(14), (0, 1, 2, 3, 4, 5, 0), "001122")
        for a in AXES:
            base = tighten(base, a, 1, 6, 3 if a == 0 else 5)
        for r in (7, 6, 5, 4):
            if r == 7 and x == 13:
                continue
            ends = {4: (0,), 5: (1,), 6: (0, 2, 4), 7: (1, 3, 5)}
            for end in ends[r]:
                words = {4: ("2110",), 5: ("20011", "21100")}.get(r)
                if words is None:
                    words = map("".join, product("012", repeat=r))
                for w in words:
                    F = path(base, tuple(range(6, 6+r))+(end,), w)
                    if F is None:
                        continue
                    for a, b in product((1, 2), AXES):
                        H = tighten(tighten(F, a, 1, 6, 1), b, 1, 6, -5, True)
                        if H is not None and all(remaining(H)):
                            stats[f"first contact {r}"] += 1
                            irregular(H, frozenset(V)-set(range(6+r)))
            print("extra", x, "contact", r, stats, flush=True)
# A star has just one target or just one source. Group together pairs
# forced by competing entries of a prescribed rectangle.

@lru_cache(maxsize=40000)
def stars(P, K, T, side):
    groups = set()
    for reverse in (False, True):
        U = P if not reverse else frozenset((j, i) for i, j in P)
        L = K if not reverse else frozenset((j, i) for i, j in K)
        for e in T:
            if e[0] % 2 != side:
                continue
            i, j = e[::-1] if reverse else e
            chosen = {i}
            while True:
                new = chosen | {s for s, t in U if t == j and s not in chosen
                                and any((s, x) in L for y, x in U
                                        if y in chosen and x != j)}
                if new == chosen:
                    break
                chosen = new
            if j not in chosen:
                group = frozenset((j, s) if reverse else (s, j) for s in chosen)
                groups.add(group)
    return sorted(groups, key=lambda m: (len(m), sorted(m)))


def cross_free(P, Z, ranks, A, B, default_source):
    for i, j in A:
        for h, l in B:
            if ranks[i] < ranks[l] or (i, l) not in Z:
                continue
            if default_source:
                if any((i, t) in Z for x, t in P-B if x == h):
                    return False
            elif any((s, l) in Z for s, y in P-A if y == j):
                return False
    return True


def valid_marks(P, K, H, A, B):
    M = A | B
    assert M <= P and all(i != j for i, j in M)
    assert all((s, t) not in K for i, j in M for s, u in P-M if u == j
               for v, t in P-M if v == i)
    if any((i, h) in H and (h, j) in H and (j, l) in H
           for i, j in M for h, l in M):
        return False
    return no_unmarked_walk(H, M)


@lru_cache(maxsize=30000)
def ordered(H, K, Z, ranks):
    # H is the union of the graphs inside the diagonal blocks.
    assert all(ranks[i] == ranks[j] for i, j in H)
    P = frozenset((i, j) for i, j in K if ranks[i] >= ranks[j])
    T = two_steps(H) & P
    for side in (0, 1):
        U = frozenset(e for e in P if e[0] % 2 == side)
        if homogeneous(U, T & U):
            return "weight"
    for A, B in product(*(stars(P, K, T, s) for s in (0, 1))):
        if any(cross_free(P, Z, ranks, A, B, d) and
               cross_free(P, Z, ranks, B, A, d) for d in (True, False)):
            if valid_marks(P, K, H, A, B):
                return "erase" if len(A) == len(B) == 1 else "group"
    return None


def test_twelve_plus(F, ranks, island=False):
    missing = remaining(F)
    if any(not m for m in missing):
        return
    G, K = graphs(F)
    H = frozenset((i, j) for i, j in G if ranks[i] == ranks[j])
    res = ordered(H, K, length_three(F), ranks)
    if res:
        stats["twelve plus " + res] += 1
        return
    if island:
        rev = (0,)*(len(ranks)-1) + (-1,)
        res = ordered(H, K, length_three(F), rev)
        if res:
            stats["twelve plus " + res] += 1
            return
    if not missing and island:
        for i, j in G:
            if max(i, j) >= 12:
                for a in AXES:
                    L = tighten(F, a, j, i, -3, True)
                    if L is not None:
                        test_twelve_plus(L, ranks, True)
                return
    assert missing, ("twelve plus", G, K, ranks)
    for L in branch(F, missing):
        test_twelve_plus(L, ranks, island)


def twelve_plus():
    global V
    V = range(12)
    words = twelve_words()
    for w in words:
        for x in (12, 13):
            select_extra(x)
            base = path(free(14), tuple(range(12))+(0,), w)
            opposite = tuple(i for i in range(12) if (i-x) % 2)
            # No incident arrows, only incoming, only outgoing, both.
            test_twelve_plus(base, (0,)*x + (1,), True)
            for i in opposite:
                for vertices, rank in (((i, x), 1), ((x, i), -1)):
                    for b in "012":
                        F = path(base, vertices, b)
                        if F is not None:
                            test_twelve_plus(F, (0,)*x+(rank,))
                for j in opposite:
                    if (i-j) % 12 not in (4, 10):
                        continue
                    for b in product("012", repeat=2):
                        F = path(base, (i, x, j), b)
                        if F is not None:
                            test_twelve_plus(F, (0,)*(x+1))


# Two disjoint base cycles A and B, and a seventh selected point X on
# one side. List ranks in the order (A, B, X) when indexing a partition.

def block_order(x, order):
    return tuple(order[i//6] for i in range(x+1))


def bases(w, x):
    select_extra(x)
    F = path(free(14), tuple(range(6))+(0,), "001122")
    return path(F, tuple(range(6, 12))+(6,), w)


def replacement(x):
    return ((x % 2 - 1) % 6, x, 1 + x % 2)


def step(i, t=1):
    return (i+t) % 6 + 6*(i//6)


BASE_ARROWS = frozenset((i, step(i)) for i in range(12))


def duplicated(F, w, x):
    unknown = remaining(F)
    if any(not t for t in unknown):
        return
    G, K = graphs(F)
    Z = length_three(F)
    i, _, j = replacement(x)
    H = BASE_ARROWS | {(i, x), (x, j)}
    res = ordered(H, K, Z, block_order(x, (0, 1, 0)))
    if not res and not any(i//6 != 1 and j//6 == 1 for i, j in G):
        res = ordered(H, K, Z, block_order(x, (1, 0, 1)))
    if res:
        stats["duplicated " + res] += 1
        return
    assert unknown, ("duplicated", w, x, G, K)
    for L in branch(F, unknown):
        duplicated(L, w, x)


def crossing_cycles(F, w, x, via):
    letters = "001122"+w
    n = 4 if via == "direct" else 3
    for i, j, k in product(range(6), range(6, 12), range(n+1)):
        m = n-k
        aa = tuple(step(i, t) for t in range(-m, 1))
        bb = tuple(step(j, t) for t in range(k+1))
        c = aa + ((x,) if via == "ab" else ()) + bb + ((x,) if via == "ba" else ())
        if any((s-t) % 2 == 0 for s, t in zip(c, c[1:]+c[:1])):
            continue
        for labels in SIX:
            if any(labels[t] != letters[a] for t, a in enumerate(c)
                   if a//6 == c[(t+1) % 6]//6):
                continue
            H = path(F, c+c[:1], labels)
            if H is None:
                continue
            offset = (j-(m+1+(via == "ab"))-aa[0]) % 6
            phase_x = (aa[0]+c.index(x)) % 6 if x in c else None
            yield H, offset, phase_x


def joined(F, w, x, offset, phase_x, mode):
    unknown = remaining(F)
    if any(not t for t in unknown):
        return
    G, K = graphs(F)
    Z = length_three(F)
    phase = [i-i//6*offset for i in range(x)] + [phase_x]
    H = frozenset((i, j) for i, j in G if phase[i] is not None and
                  phase[j] is not None and (phase[j]-phase[i]) % 6 == 1)
    H = cyclic_part(H, "001122"+w)
    if phase_x is not None and not any(h == x for h, k in H):
        return
    r = block_order(x, (0, 0, 0 if phase_x is not None else -1))
    res = ordered(H, K, Z, r)
    if not res and mode == "off":
        res = ordered(H, K, Z, block_order(x, (0, 0, 1)))
    if res:
        stats[mode + " " + res] += 1
        return
    assert unknown, ("joined", w, x, mode, G, K)
    for L in branch(F, unknown):
        joined(L, w, x, offset, phase_x, mode)


def cyclic12():
    for w, x in product(TWINS, (12, 13)):
        F = bases(w, x)
        for labels in product("012", repeat=2):
            L = path(F, replacement(x), labels)
            if L is not None:
                duplicated(L, w, x)
                for J, offset, _ in crossing_cycles(L, w, x, "direct"):
                    joined(J, w, x, offset, x % 2, "replace")
        for via in ("ab", "ba"):
            for J, offset, phase_x in crossing_cycles(F, w, x, via):
                joined(J, w, x, offset, phase_x, "cross")
        for b in "012":
            L = path(F, (x, 1-x % 2), b)
            if L is not None:
                for J, offset, _ in crossing_cycles(L, w, x, "direct"):
                    joined(J, w, x, offset, None, "out")
        for J, offset, _ in crossing_cycles(F, w, x, "direct"):
            joined(J, w, x, offset, None, "off")

# All three blocks have acyclic inter-block graph. The internal
# graph of each nonsingleton block is the corresponding six-cycle.

def dag_case(F, x, partitions, required=None, isolated=False):
    p = remaining(F)
    if any(not choices for choices in p):
        return
    if required is not None:
        choices = [(i, j) for i in V for j in V if (i//6, j//6) == required
                   and (i-j) % 2 and possible(F, i, j, 3)]
        if not choices:
            return
    K = frozenset((i, j) for i in V for j in V
                  if (i-j) % 2 == 0 and possible(F, i, j, 6))
    Z = length_three(F)
    for ranks in partitions:
        result = ordered(BASE_ARROWS, K, Z, ranks)
        if result:
            stats["dag " + result] += 1
            return
    if p:
        pref = [t for t in p if all(i//6 != 1 for i in t[0][1:])] or p
        for H in branch(F, pref):
            dag_case(H, x, partitions, required, isolated)
        return
    if required is not None:
        for i, j in choices:
            H = F
            for a in AXES:
                H = tighten(H, a, i, j, 3)
            if H is not None:
                dag_case(H, x, partitions, None, isolated)
        return
    if isolated:
        for i, j in graphs(F)[0]:
            if x in (i, j):
                for a in AXES:
                    H = tighten(F, a, j, i, -3, True)
                    if H is not None:
                        dag_case(H, x, partitions, None, True)
                return
    raise AssertionError(("ordered case", x, partitions, sorted(K)))


def ranks_for(x, arcs):
    return tuple(block_order(x, order) for order in permutations(range(3))
                 if all(order[i] < order[j] for i, j in arcs))


def dag12(case):
    for w, x in product(TWINS, (12, 13)):
        if case == "AB" and x == 13 and w[1] != "0":
            # Reverse all arrows, then exchange A and B. The first
            # cycle now has its Q triple on the side containing X.
            continue
        if w[1] == "0" and x == 13 and case != "middle":
            # Both Q triples are on the even side, with no extra vertex.
            # Their comparison uses exactly the rank-eleven two-block test.
            continue
        F = bases(w, x)
        if case == "AB":
            partitions = ranks_for(x, [(0, 1)])
            for i in (0, 1):
                for j, b in product(range(7-i, 12, 2), "012"):
                    H = path(F, (i, j), b)
                    if H is not None:
                        dag_case(H, x, partitions, isolated=True)
        else:
            arc = {"chain": (0, 1), "middle": (1, 2), "out": (2, 1),
                   "in": (1, 0), "single": None}[case]
            partitions = ranks_for(x, [(2, 0)] + ([arc] if arc else []))
            for b in "012":
                H = path(F, (x, 1-x % 2), b)
                if H is None:
                    continue
                if case in ("middle", "out"):
                    for i, c in product(range(7-x % 2, 12, 2), "012"):
                        L = path(H, (i, x) if case == "middle" else (x, i), c)
                        if L is not None:
                            dag_case(L, x, partitions)
                else:
                    dag_case(H, x, partitions, required=arc)
        print(case, w, x, stats, flush=True)

@lru_cache(maxsize=20000)
def individual(K):
    for offset in (0, 6):
        test = tuple((i, step(i, 2)) for i in range(offset, offset+6))
        if not weights(K, (test,)):
            return False
    return True


def independent(F):
    p = remaining(F)
    if any(not m for m in p):
        return
    G, K = graphs(F)
    if individual(K):
        stats["individual"] += 1
        return
    if p:
        for L in branch(F, p):
            independent(L)
        return
    for i, j in G:
        if i//6 != j//6:
            for a in AXES:
                L = tighten(F, a, j, i, -3, True)
                if L is not None:
                    independent(L)
            return
    raise AssertionError(("independent", G, K))


def independent12():
    global V
    V = range(12)
    for w in TWINS:
        F = path(free(), tuple(range(6))+(0,), "001122")
        independent(path(F, tuple(range(6, 12))+(6,), w))



def hub12():
    # Both base cycles connect in both directions only through x.
    for w, x in product(TWINS, (12, 13)):
        F = bases(w, x)
        for a in product("012", repeat=2):
            L = path(F, replacement(x), a)
            if L is None:
                continue
            for j in range(6+x % 2, 12, 2):
                for b in product("012", repeat=2):
                    H = path(L, (step(j, -1), x, step(j)), b)
                    if H is not None:
                        joined(H, w, x, (j-x % 2) % 6, x % 2, "hub")


# ---- Rank thirteen, the possible simple fourteen-cycle ----

def fourteen_words():
    seen = set()
    for gaps in product(range(11), repeat=4):
        if sum(gaps) != 10 or min(gaps[i:]+gaps[:i] for i in range(4)) != gaps:
            continue
        for first in combinations(range(10), 5):
            if 0 not in first:
                continue
            letters = iter("0" if i in first else "1" for i in range(10))
            w = "".join("2"+"".join(next(letters) for _ in range(g)) for g in gaps)
            key = canonical(w)
            if key not in seen:
                seen.add(key)
                yield w


def fourteen_graphs(w):
    # Shift four, separation at least seven. Shortfalls on the
    # coordinates with five, five and four labels sum to 1, 1 and 12.
    D = [[0]*14 for _ in V]
    first = [[0]*14 for _ in V]
    for i, j in product(V, repeat=2):
        u = (w+w)[i:i+(j-i) % 14]
        hi = [4*len(u)-11*u.count(b) for b in "012"]
        lo = [a-b for a, b in zip(hi, (1, 1, 12))]
        first[i][j] = max(lo[:2])
        D[i][j] = hi[2]
        if (i-j) % 2 and max(hi[:2]) < 7 and min(lo[:2]) > -7:
            if hi[2] < 7 and lo[2] > -7:
                return None
            if hi[2] < 7:
                D[i][j] = -7
    for h in V:
        for row in D:
            for j in V:
                row[j] = min(row[j], row[h]+D[h][j])
        if any(D[t][t] < 0 for t in V):
            return None
    G, K, Z = set(), set(), set()
    for i, j in product(V, repeat=2):
        bound = max(first[i][j], -D[j][i])
        if (i-j) % 2:
            if bound <= 4:
                G.add((i, j))
            if bound <= 12:
                Z.add((i, j))
        elif bound <= 8:
            K.add((i, j))
    return frozenset(G), frozenset(K), frozenset(Z)


def multi_group(G, K, Z):
    T = two_steps(G) & K
    ranks = (0,)*14
    candidates = stars(K, K, T, 0) + stars(K, K, T, 1)
    for size in range(1, min(6, len(candidates))+1):
        for groups in combinations(candidates, size):
            M = frozenset().union(*groups)
            A = frozenset(e for e in M if e[0] % 2 == 0)
            B = M-A
            if not no_unmarked_walk(G, M):
                continue
            if any(cross_free(K, Z, ranks, A, B, d) and
                   cross_free(K, Z, ranks, B, A, d) for d in (False, True)):
                if valid_marks(K, K, G, A, B):
                    return True
    return False


def fourteen():
    global V
    V = range(14)
    for w in fourteen_words():
        stats["fourteen types"] += 1
        g = fourteen_graphs(w)
        if g is None:
            stats["fourteen impossible"] += 1
            continue
        result = ordered(*g, (0,)*14)
        if not result:
            assert multi_group(*g), w
            result = "multiple"
        stats["fourteen "+result] += 1



def run():
    import argparse
    tasks = ("twelve", "contact", "cyclic", "independent",
             "chain", "middle", "out", "in", "single", "AB", "fourteen")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true",
                        help="Include all extended checks")
    parser.add_argument("--section", choices=tasks,
                        help="Run one extended section by itself")
    args = parser.parse_args()
    if args.section is None:
        eleven()
    selected = tasks if args.all else ((args.section,) if args.section else ())
    for task in selected:
        stats.clear()
        print("Checking", task, flush=True)
        if task == "fourteen":
            fourteen()
        elif task == "twelve":
            twelve_plus()
        elif task == "contact":
            contact12()
        elif task == "cyclic":
            cyclic12()
            hub12()
        elif task == "independent":
            independent12()
        else:
            dag12(task)
        print(task, "PASS", stats, flush=True)
        for cached in (stars, ordered, charge, full_test, cyclic_part,
                       homogeneous, individual):
            cached.cache_clear()
    if args.all:
        print("Rank 12 and rank 13 cycle checks PASS", flush=True)


if __name__ == "__main__":
    run()
