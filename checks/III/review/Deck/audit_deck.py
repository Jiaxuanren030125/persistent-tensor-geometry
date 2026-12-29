"""Independent exact finite checks for the Deletions manuscript.

Uses only Python's standard library. Run without -O. No manuscript code or data
is loaded. A formal monomial is specified by its bit support and its vector of
nonnegative integer exponents, with conjugate coefficients kept separate.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, prod


def check_constants():
    # For x in (0,1), these odd/even truncations bound atan(x) from above/below.
    def series(x, length):
        return sum((-1) ** j * x ** (2 * j + 1) / (2 * j + 1)
                   for j in range(length))

    pi_lower = 16 * series(F(1, 5), 6) - 4 * series(F(1, 239), 3)
    assert pi_lower > F('3.14')
    tau_upper = F('0.209')
    assert sum((pi_lower / 2) ** j / factorial(j) for j in range(9)) > 1 / tau_upper
    matched_twice = 1 - 4 * series(tau_upper, 3) / pi_lower
    assert matched_twice > F('0.737')
    lam_mass = F(1, 2) - (1 / F('4.003') + F('0.003')) / pi_lower
    assert lam_mass > F('0.418')
    assert F('1.001') / F('0.418') < F('2.40')
    assert F('2.002') / F('0.9999') < F('2.003')
    assert matched_twice - 4 / (pi_lower * (512 - F('2.003'))) > F('0.733')
    assert 2 * F('1.001') / F('0.733') < F('2.74')
    assert F(1, 2) - 4 / (pi_lower * (512 - F('2.003'))) > F('0.497')
    assert 2 * F('1.001') / F('0.497') < F('4.10')
    assert 11 - 2 * F('4.11') == F('2.78')
    assert F('7.94') - 2 * F('2.75') == F('2.44')
    rho = 1 / F('2.002')
    c1 = (1 - 4 * rho ** 2) / 2
    c4 = 3 + (4 + rho) ** 2 * (1 + 4 * rho ** 2 / c1)
    K, beta, eta0 = 10 ** 4, F(1, 10 ** 8), F(1, 10 ** 10)
    assert c1 * K ** 2 / 1024 >= 30
    assert c4 * K ** 2 * beta ** 2 / 2 <= F('0.001')
    assert (1 + rho ** 2) * (2 / c1) ** 4 < 10 ** 14
    assert (F('0.0001') * beta * K / eta0) ** 2 / 8 > 100
    assert beta + rho * (beta + F(1, 4)) <= 1
    assert 3 * (512 * F('1.0001') + F(1, 16)) <= 2000
    assert (8 / F('7.98')) ** 1000 > 2


def subsets(n, k):
    return tuple(combinations(range(1, n + 1), k))


def gaps(values):
    return tuple(b - a for a, b in zip((0,) + values, values))


def orders(n, k, h):
    """Enumerate weak orders as h increasing injections jointly onto [r]."""
    for r in range(k, min(n, k*h) + 1):
        for paths in product(subsets(r, k), repeat=h):
            if len(set().union(*paths)) == r:
                yield r, paths


def check_paths(n, k, h, rooted):
    """Test named-position bijections, crossing exponents and distinct charging."""
    direct = set(product(subsets(n, k), repeat=h))
    count, n_orders = len(direct), 0
    for r, paths in orders(n, k, h):
        n_orders += 1
        start = 0 if rooted else 1
        edges = []
        for copy, path in enumerate(paths):
            route = (0,) + path if rooted else path
            edges.extend((a, b, copy) for a, b in zip(route, route[1:]))
        endpoints = sorted(p[-1] for p in paths)
        if not rooted:
            edges.extend((a, b, h) for a, b in zip(endpoints, endpoints[1:]))
        crossing = [[e for e, (a, b, _) in enumerate(edges) if a <= g < b]
                    for g in range(start, r)]
        charged = set()
        for g, hits in enumerate(crossing, start):
            assert len({edges[e][2] for e in hits}) == len(hits)
            # The two short proofs of distinct charging use opposite endpoints.
            assert any((edges[e][1] == g+1 if rooted else edges[e][0] == g)
                       for e in hits)
            # Match the edge with the earliest right endpoint still available.
            e = min(set(hits) - charged, key=lambda i: edges[i][1])
            charged.add(e)
        assert len(charged) == r - start
        for positions in subsets(n, r):
            coords = (0,) + positions
            named = tuple(tuple(coords[i] for i in path) for path in paths)
            direct.remove(named)
            # Treat even identical edge parameters in different copies as distinct.
            powers = [0] * len(edges)
            for g, hits in enumerate(crossing, start):
                for e in hits:
                    powers[e] += coords[g+1] - coords[g]
            assert powers == [coords[b] - coords[a] for a, b, _ in edges]
            if not rooted:
                # Telescoping identity coefficient by coefficient, ties included.
                ends = sorted(path[-1] for path in named)
                links = powers[h * (k-1):]
                assert all(ends[-1] - sum(links[j:]) == v for j, v in enumerate(ends))
    assert not direct
    return count, n_orders


def check_merger(n, old_shape, pattern, row_ranks):
    """Compare two symbolic expansions of a product of copies of slice polynomials."""
    h, d = len(row_ranks), len(old_shape)
    row_k = max(row_ranks)
    assert set(row_ranks) == set(range(1, row_k+1))
    assert all({cell[t] for cell in pattern} == set(range(1, k+1))
               for t, k in enumerate(old_shape))
    row_choices = subsets(n, row_k)
    widths = tuple(sum(old_shape[:t]) for t in range(d))
    width = sum(old_shape)
    direct, merged = Counter(), Counter()
    for cols in product(*(subsets(n, k) for k in old_shape), repeat=h):
        powers = [0] * (2*width)
        for c in range(h):
            for t in range(d):
                for j, v in enumerate(gaps(cols[c*d+t])):
                    powers[(c % 2)*width + widths[t]+j] += v
        for rows in row_choices:
            support = frozenset(
                (rows[row_ranks[c]-1],) + tuple(cols[c*d+t][cell[t]-1] for t in range(d))
                for c in range(h) for cell in pattern)
            direct[support, gaps(rows) + tuple(powers)] += 1
    for joint in product(*(orders(n, k, h) for k in old_shape)):
        shape = tuple(r for r, _ in joint)
        merged_pattern = set()
        for c in range(h):
            for cell in pattern:
                merged_pattern.add(
                    (row_ranks[c],) + tuple(joint[t][1][c][cell[t]-1] for t in range(d)))
        assert all(len({cell[t] for cell in merged_pattern}) == size
                   for t, size in enumerate((row_k,) + shape))
        for choices in product(*(subsets(n, r) for r in shape)):
            exponents = [0] * (2*width)
            for t, (_, paths) in enumerate(joint):
                for g, length in enumerate(gaps(choices[t]), 1):
                    for c, path in enumerate(paths):
                        crossing_index = sum(i < g for i in path)
                        if crossing_index < len(path):
                            exponents[(c % 2)*width + widths[t] + crossing_index] += length
            for rows in row_choices:
                selectors = (rows,) + choices
                support = frozenset(tuple(seq[i-1] for seq, i in zip(selectors, p))
                                    for p in merged_pattern)
                merged[support, gaps(rows) + tuple(exponents)] += 1
    assert direct == merged
    return direct.total(), len(direct), max(direct.values())


def check_trace_counts(n, d):
    """Compare masks with the binomial formula, before specializing p+q to one."""
    choices = tuple(s for k in range(n+1) for s in subsets(n, k))
    counts = Counter()
    for mask in product(choices, repeat=d):
        selected = [tuple((r, tuple(path[i-1] for i in r)) for k in range(1, len(path)+1)
                          for r in subsets(len(path), k)) for path in mask]
        for data in product(*selected):
            counts[data, sum(map(len, mask))] += 1
    axis_pairs = [(r, i) for r in choices if r for i in subsets(n, len(r))
                  if all(a <= b for a, b in zip(gaps(r), gaps(i)))]
    tests = 0
    for data in product(axis_pairs, repeat=d):
        prefix_count = prod(comb(g-1, a-1) for r, i in data
                            for a, g in zip(gaps(r), gaps(i)))
        tail = sum(n-i[-1] for _, i in data)
        picked = sum(r[-1] for r, _ in data)
        for k in range(tail+1):
            assert counts.pop((data, picked+k)) == prefix_count * comb(tail, k)
            tests += 1
    assert not counts
    return tests


def check_principal(n, d, k):
    """Conditional membership-pattern kernel, checked on labelled subsets."""
    L = min(n, d*k)
    multiplicities = Counter()
    totals = set()
    for card in subsets(n, L):
        hist = Counter()
        for choices in product(combinations(card, k), repeat=d):
            multiplicities[choices] += 1
            hist[len(set().union(*choices))] += 1
        totals.add(sum(F(count, comb(n-s, L-s)) for s, count in hist.items()))
    assert totals == {F(comb(n, k)**d, comb(n, L))}
    assert len(multiplicities) == comb(n, k)**d
    for choices, count in multiplicities.items():
        s = len(set().union(*choices))
        assert count == comb(n-s, L-s)
    return len(multiplicities), multiplicities.total()


def check_window(n, b):
    """Recover old exponents and supports from forced and free merged gaps."""
    tests = 0
    for k in range(1, n+1):
        left, right = Counter(), Counter()
        for starts in subsets(n, k):
            windows = tuple(tuple(range(a, a+b)) for a in starts)
            left[windows, gaps(starts)] += 1
        for rho in product(range(1, b+1), repeat=k-1):
            rank_starts = tuple(sum(rho[:j]) for j in range(k))
            free = {0} | {rank_starts[j] for j in range(1, k) if rho[j-1] == b}
            for levels in subsets(n+b-1, b+sum(rho)):
                zero_based = tuple(x-1 for x in gaps(levels))
                if any(x and j not in free for j, x in enumerate(zero_based)):
                    continue
                windows = tuple(levels[s:s+b] for s in rank_starts)
                powers = tuple(v + (zero_based[s] if s in free else 0)
                               for v, s in zip((1,) + rho, rank_starts))
                right[windows, powers] += 1
        assert left == right
        tests += left.total()
    return tests


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_constants()
    print("Rational constant inequalities passed")
    for rooted in (False, True):
        results = [check_paths(6, k, h, rooted) for k in (1, 2, 3) for h in range(1, 5)]
        print("Rooted", rooted, "named assignments and orders", tuple(map(sum, zip(*results))))
    patterns = [p for length in (2, 3, 4)
                for p in combinations(tuple(product((1, 2), repeat=2)), length)
                if all({cell[t] for cell in p} == {1, 2} for t in (0, 1))]
    results = [check_merger(3, (2, 2), p, ranks) for p in patterns
               for ranks in ((1, 1, 1, 1), (1, 1, 2, 2), (1, 2, 2, 3))]
    results.append(check_merger(3, (2, 2, 2), ((1, 1, 2), (1, 2, 1), (2, 1, 1)), (1, 1, 2)))
    print("Merge cases, terms, monomials and maximum multiplicity",
          len(results), sum(r[0] for r in results), sum(r[1] for r in results), max(r[2] for r in results))
    print("Mask coefficient counts", [check_trace_counts(*case)
                                     for case in ((6, 1), (4, 2), (3, 3), (2, 4))])
    print("Principal tuples and total embeddings", [check_principal(*case)
          for case in ((8, 3, 2), (7, 2, 3), (5, 3, 3), (7, 4, 1))])
    print("Window lists", sum(check_window(6, b) for b in range(1, 5)))


if __name__ == "__main__":
    main()
