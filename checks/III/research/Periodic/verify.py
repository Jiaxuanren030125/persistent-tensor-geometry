"""Finite tests for Periodic.tex. Run with Python 3.10+ and no dependencies."""
from collections import Counter
from itertools import product
from math import prod


# Entries of sparse integer matrices are addressed by (target label, source label).
# The labels for the central box and large box differ from the table labels.
def identity(labels):
    return {(x, x): 1 for x in labels}


def compose(after, before):
    result = Counter()
    for (t, m), a in after.items():
        for (n, s), b in before.items():
            if n == m:
                result[t, s] += a * b
    return dict(result)


L = 16  # One step is h = 1/16 of a cell.


def shift(p, n=1):
    return (p[0] + n, p[1] + n)


def step(p, axis):
    return (p[0] + (axis == 0), p[1] + (axis == 1))


def large(p):
    return all(0 <= v < L for v in p)


def small(p):
    return all(1 <= v < L - 1 for v in p)


def strip(p):
    x, y = p
    return small(p) or (-L <= x < 1 and L - 3 <= y < L - 1)


def table(p):
    x, y = p
    if not (-1 <= x < L - 1 and 1 <= y < L + 1):
        return ''
    i = (x >= 1) + (x >= 3)
    j = (y >= L - 3) + (y >= L - 1)
    return (('', 'd', ''), ('u', 'ud', 'u'), ('v', 'd', ''))[j][i]


def table_edge(p, axis):
    a = table(p)
    b = table(step(p, axis))
    if a == b:
        return identity(a)
    if not a or not b:
        return {}
    return {
        ('u', 'ud'): {('u', 'u'): 1},
        ('ud', 'u'): {('u', 'u'): 1},
        ('d', 'ud'): {('d', 'd'): 1},
        ('ud', 'd'): {('d', 'd'): 1, ('d', 'u'): 1},
        ('u', 'v'): {('v', 'u'): 1},
        ('v', 'd'): {('d', 'v'): 1},
    }[a, b]


def module_edge(p, axis):
    result = table_edge(p, axis)
    if small(p) and small(step(p, axis)):
        result['c', 'c'] = 1
    return result


def target_edge(p, axis):
    return identity('b') if large(p) and large(step(p, axis)) else {}


def along(p, axes, edge, labels):
    result = identity(labels)
    for i in axes:
        result = compose(edge(p, i), result)
        p = step(p, i)
    return result


def alpha(p):
    result = {}
    if large(p):
        if small(shift(p)):
            result['c', 'b'] = 1
        if 'd' in table(shift(p)):
            result['d', 'b'] = 1
    return result


def beta(p):
    result = {}
    if large(shift(p)):
        if small(p):
            result['b', 'c'] = 1
        if 'u' in table(p):
            result['b', 'u'] = 1
    return result


def check_table():
    grades = edges = survivors = 0
    for p in product(range(-4, L + 4), repeat=2):
        grades += 1
        labels = table(p) + ('c' if small(p) else '')
        assert along(p, (0, 1), module_edge, labels) == along(p, (1, 0), module_edge, labels)
        for i in range(2):
            edges += 1
            assert compose(module_edge(shift(p), i), alpha(p)) == compose(
                alpha(step(p, i)), target_edge(p, i)
            )
            assert compose(target_edge(shift(p), i), beta(p)) == compose(
                beta(step(p, i)), module_edge(p, i)
            )
        assert compose(beta(shift(p)), alpha(p)) == (
            identity('b') if large(p) and large(shift(p, 2)) else {}
        )
        assert compose(alpha(shift(p)), beta(p)) == along(p, (0, 0, 1, 1), module_edge, labels)
        n_return = along(p, (0, 0, 1, 1), table_edge, table(p))
        if n_return:
            survivors += 1
            assert n_return == {('d', 'u'): 1}
            assert not small(p)
    assert survivors == 4
    print(f"Corner module passed on {grades} grades, {edges} edges, {survivors} surviving table arrows")


def check_strip():
    checked = 0
    for x in product(range(-L - 2, L + 2), repeat=2):
        for j in range(L + 3):
            y = shift(x, j)
            left, right = shift(x, -1), shift(y)
            if strip(left) and strip(right):
                assert large(x) and large(y)
            if large(left) and large(right):
                assert strip(x) and strip(y)
            checked += 1
    low = (1, 1)
    left = (-L, L - 3)
    high = (1, L - 3)
    for u in (1, 2):
        assert all(strip(p) for p in (low, high, left, shift(low, 2 * u)))
        assert large(shift(low, u)) and large(shift(high, u)) and not large(shift(left, u))
    print(f"Strip rank erosion passed on {checked} diagonal spans and the two integral lower tests")


def check_covers():
    # Numerical inequality in the probabilistic proof of F155-01, Lemma 7.1.
    m = 28
    pairs = m**3 // 3 - 1
    assert (2*m + 1)**3 * (15625 - 27)**pairs < 15625**pairs
    print(f"Rigid transversal union bound passed exactly at m = {m} with {pairs} pairs")
    cases = points = 0
    for q in range(1, 12):
        for k in range(2, 13):
            n = 4 * k * q + 1
            j = set(range(0, q)) | set(range(2 * q, 3 * q)) | set(range(4 * q, 5 * q))
            union = Counter((t + u) % n for t in j for u in (0, q))
            assert union == Counter(range(6 * q))
            for mark in (0, q):
                starts = [mark] + [4 * i * q for i in range(1, k)]
                counts = Counter((u + v) % n for u in starts for v in union)
                assert set(counts) == set(range(n)) and set(counts.values()) == {1, 2}
                cases += 1
                points += n
    print(f"Marked and unmarked periodic covers passed on {cases} cyclic models and {points} residues")


def minus(z, a):
    return tuple(i - j for i, j in zip(z, a))


def plus(z, a):
    return tuple(i + j for i, j in zip(z, a))


def window(f, e):
    return set.intersection(*({plus(w, a) for w in e} for a in f))


def check_finite():
    e = set(product(range(3), repeat=2))
    candidates = sorted(product((-1, 0), (0, 1)))
    cases = 0
    for bits in product((0, 1), repeat=len(candidates)):
        f = [a for a, bit in zip(candidates, bits) if bit]
        if not f:
            continue
        w = window(f, e)
        span = [max(coords) - min(coords) for coords in zip(*f)]
        assert len(w) == prod(3 - x for x in span)
        boundary = e - {minus(z, f[0]) for z in w}
        for x in product((0, 1), repeat=len(e)):
            pattern = dict(zip(sorted(e), x))
            output = {z: prod(1 + pattern[minus(z, a)] for a in f) for z in w}
            recovered = {v: pattern[v] for v in boundary}
            for z in sorted(w):
                count = output[z].bit_length() - 1
                recovered[minus(z, f[0])] = count - sum(recovered[minus(z, a)] for a in f[1:])
            assert pattern == recovered
            cases += 1
    print(f"Boundary recovery passed on {cases} finite mask and input pairs")


def check_phases():
    # Elementary analogue only. This tile also admits a fully periodic tiling.
    e = set(product(range(3), repeat=3))
    f = set(product((0, 1), (0,), (0, 1)))
    w = window(f, e)
    orbits = sorted({(i, j) for i, j, k in e if i % 2 == 0})
    patches = set()
    for bits in product((0, 1), repeat=len(orbits)):
        choice = dict(zip(orbits, bits))
        patch = frozenset((i, j, k) for i, j, k in e if i % 2 == 0 and choice[i, j] == k % 2)
        assert all(sum(minus(z, a) in patch for a in f) == 1 for z in w)
        patches.add(patch)
    assert len(patches) == 2 ** len(orbits)
    print(f"Alternating choices gave {len(patches)} distinct patches with one common output")



def span2(*vectors):
    """Linear span represented by all binary strings in the span over F_2."""
    result = {0}
    for v in vectors:
        result |= {u ^ v for u in result}
    return frozenset(result)


def check_colours():
    # In a four-space with a common line spanned by 1, choose three planes.
    configurations = [
        [span2(1, v) for v in (2, 4, 6)],
        [span2(1, v) for v in (2, 4, 8)],
    ]
    for select in product((0, 1), repeat=3):
        ranks = []
        for c in configurations:
            common = frozenset(range(16))
            for bit, plane in zip(select, c):
                if bit:
                    common &= plane
            ranks.append(len(common).bit_length() - 1)
        assert ranks[0] == ranks[1]
    assert [len(span2(*set().union(*planes))) for planes in configurations] == [8, 16]

    # All tensor planes of the two possible types over F_2.
    family = [span2(v, 4 * v) for v in (1, 2, 3)]
    family += [span2(v, 2 * v) for v in (1, 4, 5)]
    assert len(set(family)) == 6
    assert not any(len(a & b & c) > 1 for a, b, c in product(family, repeat=3) if len({a,b,c}) == 3)

    # Four observed cells, possible active input centres indexed from -1 through 3.
    possible = set()
    for activity in product((-1, 0, 1), repeat=5):
        labels = []
        for i in range(4):
            active = [x for x in activity[i:i+2] if x >= 0]
            if len(active) != 1:
                break
            labels.append(active[0])
        if len(labels) == 4:
            possible.add(tuple(labels))
    assert (0, 0, 0, 0) in possible and (0, 1, 0, 1) not in possible
    print(f"Binary plane tests passed, with {len(possible)} feasible label words out of 16")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without the -O flag so the checks execute")
    for L in (16, 6):
        print(f"Corner module at h = 1/{L}")
        check_table()
    for L in (16, 8):
        print(f"Strip at h = 1/{L}")
        check_strip()
    check_covers()
    check_finite()
    check_phases()
    check_colours()
    print("Finite checks only. No infinite tiling theorem or formal proof was replayed.")
