"""Small integer tests for the additional reductions in REPORT.md. Python 3.10+."""
from collections import Counter
from itertools import combinations, product
from math import comb


def bits(n):
    return product(range(2), repeat=n)


def gate():
    # Enumerate every assignment to the 3+4+5 sites and the next site's bit.
    # The external equality ports are open. The last rim edge is ignored.
    legal = Counter()
    for s in bits(13):
        r = [u ^ v for u, v in zip(s, s[1:])]
        if any(r[i] for i in range(11) if i not in (2, 6)):
            continue
        for b in (0, 1):
            if s[3] > s[0] or s[4] > (s[7] == b):
                continue
            if r[2] and (r[6] ^ (1-b)):
                continue
            legal[b, s[1], s[8], s[12], s[5]] += 1
    assert legal == Counter((b, a, x, nxt, a & (x == b)) for b, a, x, nxt in bits(4))
    print("16384 wheel gate cases, 16 valid and unique.")


def check_grid(n, clauses):
    # Entry [j][i] is a bit mask of the values of variable i satisfying clause j.
    eligible = {(i, j, x) for j, clause in enumerate(clauses)
                for i, mask in enumerate(clause) for x in range(2) if mask >> x & 1}
    truth = Counter(xs for xs in bits(n)
                    if all(any((i, j, x) in eligible for i, x in enumerate(xs)) for j in range(n)))
    assignments = Counter()
    for labels in bits(2*n*(n-1)):
        ok = True
        for i, j in product(range(n), repeat=2):
            first = i*(n-1)
            x = labels[first+max(j-1, 0)]
            if j+1 < n and labels[first+j] != x:
                ok = False
                break
            k = n*(n-1) + j*(n-1) + i
            before = labels[k-1] if i else 0
            after = labels[k] if i+1 < n else 1
            if after != (before or (i, j, x) in eligible):
                ok = False
                break
        if ok:
            assignments[labels[:n*(n-1):n-1]] += 1
    assert assignments == truth


def balanced(n):
    edges = list(combinations(range(n), 2))
    words = [(0,) + x for x in bits(n-1) if sum(x)*(n-sum(x)) == n*n//4]
    cut_masks = [sum((w[i] ^ w[j]) << t for t, (i, j) in enumerate(edges)) for w in words]
    for pins in range(1 << len(edges)):
        comp = list(range(n))
        for t, (i, j) in enumerate(edges):
            if pins >> t & 1:
                comp = [comp[i] if v == comp[j] else v for v in comp]
        sizes = Counter(comp)
        del sizes[comp[0]]
        f = [1] + [0]*n
        for s in sizes.values():
            for j in range(n, s-1, -1):
                f[j] += f[j-s]
        assert sum(f[j] for j in {n//2, (n+1)//2}) == sum(not (pins & x) for x in cut_masks)


def fast_factors(r):
    # Compare formal lists of path factors, keeping every repeated root path.
    words = tuple(bits(r))
    for x in words:
        brute = []
        for b in words:
            y = int(x == b)
            for idx, odd in enumerate((1,) + (0,)*r):
                if odd != y:
                    brute.append(("root", b, idx))
            for j in range(r):
                if (y ^ x[j]) != 1-b[j]:
                    brute.append(("slot", b, j))
        fast = [("root", x, j+1) for j in range(r)]
        fast.extend(("root", b, 0) for b in words if b != x)
        fast.extend(("slot", b, j) for j in range(r) for b in words if b != x and b[j] == x[j])
        assert Counter(brute) == Counter(fast)


def short_checks():
    def cut_words(a, b, c, d):
        edges = [(0, 1), (1, 2), (2, 0), (a, 3), (3, 4), (4, 5), (5, b),
                 (c, 6), (6, 7), (7, 8), (8, d)]
        return {sum((w[i] ^ w[j]) << t for t, (i, j) in enumerate(edges))
                for w in ((0,) + z for z in bits(8))}
    left, right = cut_words(2, 0, 2, 1), cut_words(1, 0, 0, 2)
    for sub in combinations(range(11), 3):
        mask = sum(1 << j for j in sub)
        assert {w & mask for w in left} == {w & mask for w in right}
    common = left & right
    assert (len(left), len(right), len(common)) == (256, 256, 64)
    # Two long cycle tests on the second graph, applied to the first.
    checks = (1 + (15 << 3), 4 + (15 << 7))
    for w in left:
        a, b = [(h & w).bit_count() for h in checks]
        coeff = comb(2, 2) - comb(1+a, 2) - comb(1+b, 2) + comb(a+b, 2)
        assert coeff % 2 == (w in common)
    cosets = {frozenset(v ^ w for w in common) for v in right}
    assert len(cosets) == 4 and set().union(*cosets) == right
    print("165 equal triple projections, two independent parity filters, four cosets.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required.")
    gate()
    for row in product(range(4), repeat=4):
        check_grid(2, [row[:2], row[2:]])
    for row in product(range(4), repeat=3):
        check_grid(3, [row, (2, 1, 2), (1, 0, 2)])
    print("320 CNF instances tested on all binary grid edge assignments.")
    for n in range(3, 7):
        balanced(n)
    print("33864 zero-edge graphs of orders 3 through 6 checked.")
    for r in (2, 4, 6, 8):
        fast_factors(r)
    print("340 local words checked, with formal path multiplicities.")
    short_checks()
