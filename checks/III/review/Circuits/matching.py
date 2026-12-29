"""Exhaust the paired wheel for a three-vertex path after mandatory equalities."""
from collections import Counter
from itertools import product


def bits(r):
    return product(range(2), repeat=r)


def check():
    # Ordered incidence list at the three successive path vertices.
    incidence = ((0,), (0, 1), (1,))
    length = 12*sum(len(t)*2**len(t) for t in incidence)
    classes = list(range(length))
    pairs, chains = [], {0: [[], []], 1: [[], []]}

    def unify(i, j):
        u, v = classes[i], classes[j]
        classes[:] = [u if c == v else c for c in classes]

    def pair(i, j, allowed, mark=None):
        pairs.append((i, j, frozenset(allowed), mark))

    def link(i, j):
        for s in (0, 1):
            pair(i+s, j+s, [(0, 0), (1, 1)])
            unify(i+s, j+s)

    a = 0
    for v, positions in enumerate(incidence):
        for word in bits(len(positions)):
            for j, (axis, b) in enumerate(zip(positions, word)):
                z, x, r = a+3, a+7, length+a
                pair(r+2, r+6, [(u, w) for u, w in bits(2) if not (u and w == b)])
                other = [i for i in range(12) if i not in (2, 6)]
                for i, t in zip(other[::2], other[1::2]):
                    pair(r+i, r+t, [(0, 0), (0, 1)] if t == 11 else [(0, 0)])
                for i in other[:-1]:
                    unify(a+i, a+i+1)
                pair(z, a, [(u, w) for u, w in bits(2) if u <= w])
                pair(z+1, x, [(u, w) for u, w in bits(2) if u <= (w == b)])
                if j == 0:
                    pair(a+1, a+2, [(1, 1)])
                else:
                    link(a+1, a-12+5)
                if j+1 == len(positions):
                    pair(z+2, z+3, [(0, 0), (1, 1)], (v, word))
                chains[axis][v-axis].append(x+1)
                a += 12
    for left, right in chains.values():
        link(left[0], right[0])
        for chain in (left, right):
            for u, w in zip(chain, chain[1:]):
                link(u+2, w)
            pair(chain[-1]+2, chain[-1]+3, bits(2))
    assert sorted(i for u, v, *_ in pairs for i in (u, v)) == list(range(2*length))
    # Every union above is forced by the actual paired tables. Fix incoming
    # pins from their tables and exhaust every other residual configuration.
    pins = {classes[i] for i, j, allowed, _ in pairs if allowed == {(1, 1)}}
    free = sorted(set(classes) - pins)
    lookup = [free.index(i) if i not in pins else len(free) for i in classes]
    polynomial = Counter()
    for assignment in bits(len(free)):
        assignment += (1,)
        s = [assignment[i] for i in lookup]
        observed = s + [u ^ w for u, w in zip(s, s[1:]+s[:1])]
        term = []
        for i, j, allowed, mark in pairs:
            if (observed[i], observed[j]) not in allowed:
                break
            if mark and observed[i]:
                term.append(mark)
        else:
            polynomial[tuple(term)] += 1
    expected = Counter(((0, (x,)), (1, (x, y)), (2, (y,))) for x, y in bits(2))
    assert polynomial == expected
    print(length, "pairs,", 2**len(free), "assignments after equalities and pins, four unique terms.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required.")
    check()
