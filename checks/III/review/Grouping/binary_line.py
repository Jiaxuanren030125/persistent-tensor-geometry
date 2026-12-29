"""Exhaustive finite lemma for five sites, binary retained edges, sparsity three.

The proof that this finite check implies real/integer uniqueness is in REPORT.md.
Run with python -B binary_line.py. No third-party packages are needed.
"""

from collections import Counter
from itertools import combinations, permutations, product


EDGES = tuple(combinations(range(5), 2))
INNER = tuple(i for i, e in enumerate(EDGES) if 4 not in e)
ORDERS = tuple(row for row in permutations(range(5)) if row[0] < row[-1])
ALL = (1 << len(ORDERS)) - 1


def cut_indices(side):
    return tuple(j for j, (a, b) in enumerate(EDGES) if (a in side) != (b in side))


def make_chains():
    cuts = sorted({cut_indices(row[:k]) for row in ORDERS for k in (1, 2, 3, 4)})
    assert len(cuts) == 15
    chains = [tuple(cuts.index(cut_indices(row[:k])) for k in (1, 2, 3, 4))
              for row in ORDERS]
    assert len(set(chains)) == len(ORDERS) == 60
    return cuts, chains


def projective_directions():
    # One representative per nonzero ternary line. Fix its first nonzero entry.
    for start in range(len(EDGES)):
        for tail in product((0, 1, -1), repeat=len(EDGES) - start - 1):
            yield (0,) * start + (1,) + tail


def count_masks():
    cuts, chains = make_chains()
    directions, sizes = {}, Counter()
    for z in projective_directions():
        values = [sum(z[j] for j in cut) % 3 for cut in cuts]
        mask = sum(1 << j for j, (a, b, c, d) in enumerate(chains)
                   if values[a] == values[b] == values[c] == values[d])
        sizes[mask.bit_count()] += 1
        if mask.bit_count() >= 12:
            assert mask not in directions
            directions[mask] = z
    assert sum(sizes.values()) == (3**10 - 1) // 2
    assert max(sizes) == 24
    # If three masks cover, each has size at least 60 - 24 - 24.
    assert len(directions) == 392
    return directions, sizes


def covering_triples(directions):
    keys = sorted(directions, key=int.bit_count, reverse=True)
    for i, a in enumerate(keys):
        for j in range(i + 1, len(keys)):
            b = keys[j]
            missing = ALL ^ (a | b)
            if missing.bit_count() > b.bit_count():
                continue
            for c in keys[j + 1:]:
                if c.bit_count() < missing.bit_count():
                    break
                if a | b | c == ALL:
                    yield tuple(directions[x] for x in (a, b, c))


def oriented_triples(triples):
    # Candidate minus base. At a binary inner edge all nonzero differences
    # must point in the same direction for a fixed base. Center edges are free.
    for triple in triples:
        for signs in product((1, -1), repeat=3):
            rows = [tuple(s * v for v in z) for s, z in zip(signs, triple)]
            if all(len({row[e] for row in rows} - {0}) <= 1 for e in INNER):
                yield rows


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    directions, sizes = count_masks()
    triples = list(covering_triples(directions))
    assert len(triples) == 30
    seen = Counter()
    for rows in oriented_triples(triples):
        active = [e for e in INNER if any(row[e] for row in rows)]
        assert len(active) == 1
        e, = active
        a, b = EDGES[e]
        i, j = EDGES.index((a, 4)), EDGES.index((b, 4))
        t = rows[0][e]
        assert t in (-1, 1) and all(row[e] == t for row in rows)
        for row in rows:
            assert {s for s, v in enumerate(row) if v} == {e, i, j}
        offsets = {(row[i], row[j]) for row in rows}
        assert offsets == {(t, -t), (-t, t), (-t, -t)}
        # This ternary set has no nonzero translation stabilizer.
        for x, y in product((-1, 0, 1), repeat=2):
            moved = {((u + x + 1) % 3 - 1, (v + y + 1) % 3 - 1)
                     for u, v in offsets}
            assert (moved == offsets) == (x == y == 0)
        seen[e, t] += 1
    assert seen == Counter(product(INNER, (1, -1)))
    print("Projective directions", sum(sizes.values()), "largest mask", max(sizes))
    print("Mask sizes and counts", sorted(sizes.items()))
    print("Directions with at least 12 orders", len(directions))
    print("Unoriented covers", len(triples), "binary-compatible orientations", sum(seen.values()))
    print("PASS")


if __name__ == "__main__":
    main()
