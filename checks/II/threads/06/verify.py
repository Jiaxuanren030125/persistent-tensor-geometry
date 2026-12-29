"""Exact finite checks accompanying the proofs. Standard library Python 3.10+."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb
from pathlib import Path
import argparse
import json


def toggle(s, t):
    if t in s:
        s.remove(t)
    else:
        s.add(t)


def differentiate(mon, deriv):
    result = set()
    for j, c in enumerate(mon):
        for term in deriv(c):
            toggle(result, mon[:j] + term + mon[j + 1:])
    return result


def check_resolution():
    """Diamond, two positive letters x and x^2, x^3=0.
    Two nonidentity edge restrictions kill x and the others preserve it.
    Work in characteristic two. Check (total word length <= 3) cohomology.
    """
    labels = [s for n in (1, 2, 3) for s in combinations(range(4), n)
              if all((u & v) == u for u, v in zip(s, s[1:]))]
    assert Counter(map(len, labels)) == {1: 4, 2: 5, 3: 2}

    def live(u, v):
        return (u == v or (u, v) in ((0, 2), (1, 3)))

    for s in labels:
        if len(s) == 3:
            u, v, w = s
            assert (live(u, v) and live(v, w)) == live(u, w)

    @lru_cache(None)
    def dg(gen):
        s, word = gen
        result = set()
        if len(s) > 1:
            for j in range(len(s)):
                if j or live(s[0], s[1]):
                    toggle(result, ((s[:j] + s[j + 1:], word),))
        for cut in range(1, len(word)):
            if word[cut - 1] == word[cut] == 1:
                toggle(result, ((s, word[:cut - 1] + (2,) + word[cut + 1:]),))
            for a in range(len(s)):
                if live(s[0], s[a]):
                    toggle(result, ((s[:a + 1], word[:cut]), (s[a:], word[cut:])))
        return result

    def deg(mon):
        return sum(sum(2 * i - 1 for i in w) + 2 - len(s) for s, w in mon)

    def weight(mon):
        return sum(len(w) for _, w in mon)

    def counit(mon, vertex):
        if any(len(s) != 1 or len(w) != 1 or not live(s[0], vertex) for s, w in mon):
            return 0
        power = sum(w[0] for _, w in mon)
        return 1 << power if power < 3 else 0

    gens = [(s, w) for s in labels for ell in range(1, 6)
            for w in product((1, 2), repeat=ell)]
    for gen in gens:
        d2 = set()
        for term in dg(gen):
            assert weight(term) <= weight((gen,))
            assert deg(term) == deg((gen,)) + 1
            d2 ^= differentiate(term, dg)
        assert not d2
    profiles = []
    for v in range(4):
        basis = [[] for _ in range(4)]
        basis[0].append(())
        for weight_left in range(1, 4):
            for gen in gens:
                s, w = gen
                if (s[-1] & v) == s[-1] and len(w) <= weight_left:
                    for rest in basis[weight_left - len(w)]:
                        basis[weight_left].append((gen,) + rest)
        terms = [t for block in basis for t in block]
        bydeg = defaultdict(dict)
        for term in terms:
            g = bydeg[deg(term)]
            g[term] = len(g)
        ranks = Counter()
        piv = defaultdict(dict)
        for mon in terms:
            level = deg(mon)
            col, aug = 0, 0
            for t in differentiate(mon, dg):
                col ^= 1 << bydeg[level + 1][t]
                aug ^= counit(t, v)
            assert aug == 0
            while col:
                j = col.bit_length() - 1
                if j not in piv[level]:
                    piv[level][j] = col
                    ranks[level] += 1
                    break
                col ^= piv[level][j]
        betti = {d: len(g) - ranks[d] - ranks[d-1] for d, g in bydeg.items()}
        assert {d: b for d, b in betti.items() if b} == {0: 1, 2: 1, 4: 1}
        assert all(counit((((v,), (i,)),), v) == 1 << i for i in (1, 2))
        profiles.append([len(terms), sum(ranks.values())])
    return {"d_squared_generators": len(gens), "weight_3_terms_and_total_ranks": profiles}


def check_counts():
    """Acyclic pairs a->b, z->w. Multiplication x^2=y or 0,
    b*x=x*b=w, a*x=x*a=z. Weight-two test dR=L1 L2 at an arrow target.
    """
    out = {}
    for square in (0, 1):
        counts = []
        for thick in (False, True):
            # Degree two values X=(x,b). Include choices for the old vertex
            # and a new vertex, with identity arrow on the target algebra.
            limit = 4 if thick else 2
            data = []
            for sel in range(8):
                total = 0
                for first, second in product(range(limit), repeat=2):
                    # Simultaneously exclude zeros of L1, L2 and L1+L2.
                    mult = square * (first & second & 1)
                    error = ((first >> 1) & second) ^ ((second >> 1) & first)
                    for r in range(2 if thick else 1):
                        if mult or r != error:
                            continue
                        vec = (first, second, first ^ second)
                        solutions = 1
                        for j, val in enumerate(vec):
                            if sel & (1 << j):
                                solutions *= sum(val == 2 * a for a in range(2 if thick else 1))
                        total += solutions
                denom = 4 if thick else 1  # two independently chosen degree 2 generators
                assert total % denom == 0
                data.append(total // denom)
            counts.append(data)
        assert counts[0] == counts[1]
        assert counts[0][0] == (3 if square else 4)
        assert counts[0][0] - counts[0][1] - counts[0][2] + counts[0][3] == 1 - square
        out[str(square)] = counts[0]
    return out


def check_words():
    out = {}
    for m in range(2, 25):
        def dg(a):
            t, j = a
            return [(("u", i), (t, j - i)) for i in range(1, j)]
        for t, j in product("uv", range(1, m + 1)):
            if t == "u" and j == m:
                continue
            d2 = set()
            for term in dg((t, j)):
                d2 ^= differentiate(term, dg)
            assert not d2
        terms = {"y"}
        for _ in range(m-1):
            terms = {"x" + t for t in terms} ^ {t + "x" for t in terms}
        assert terms == {"x"*(m-1-i) + "y" + "x"*i for i in range(m) if comb(m-1, i) & 1}
        surv = []
        for u, v in product(range(4), repeat=2):
            cov = [u] * (m-1) + [v]
            parity = sum(all(mask & (1 if c == "x" else 2) for c, mask in zip(word, cov))
                         for word in terms) % 2
            if parity:
                surv.append([u, v])
        assert len(surv) == (6 if m == 2 else 4)
        if m > 2:
            assert surv == [[1, 2], [1, 3], [3, 1], [3, 2]]
        out[str(m)] = [len(terms), len(surv)]
    return out


def check_clock():
    # Each sampled time is affine on [1,5/4), so endpoint tests suffice.
    for i, (c, d) in enumerate([(0, 0), (1, 0), (0, 2), (1, 2), (0, 4)]):
        assert i <= c+d < i+1
        assert c+d*Fraction(5, 4) <= i+1
    ticks = [Fraction(n, 2) for n in (0, 2, 4, 5, 6, 8, 10)]
    step = Fraction(5, 2)
    cells = sorted({t for t in ticks + [v-step for v in ticks] if 0 <= t < step})
    def stage(t):
        return max(i for i, v in enumerate(ticks) if v <= t)
    pairs = [[stage(t), stage(t + step) - 3] for t in cells]
    assert pairs == [[0, 0], [0, 1], [1, 1], [1, 2], [2, 2]]
    return pairs


def check_residue():
    def mul(a, b):
        return ((a * (b & 1)) ^ (a * (b & 2)) ^ (a * (b & 4)) ^ (a * (b & 8))) & 15

    ring = range(16)
    pairs = list(product(ring, repeat=2))
    def cob(f):
        return mul(2, f[1]) ^ mul(8, f[0])
    # Include arbitrary representatives in the nonzero adjacent class.
    adj = {p for p in pairs if p[0] & 1 and not cob(p)}
    opts = range(1, 16, 2)
    assert adj == set(product(opts, [4, 12]))
    primary_rhs = {mul(p[0], q[1]) for p in adj for q in adj}
    primary = {p for p in pairs if cob(p) in primary_rhs}
    assert all(p[1] % 4 == 2 for p in primary)
    secondary_rhs = {mul(x[0], j[1]) for x in adj for j in primary}
    secondary_rhs = {a ^ mul(j[0], x[1]) for a in secondary_rhs for j in primary for x in adj}
    secondary = {p for p in pairs if cob(p) in secondary_rhs}
    assert all(p[1] % 2 == 1 for p in secondary)
    term1 = {mul(x[0], z[1]) for x in adj for z in secondary}
    term2 = {mul(h[0], j[1]) for h in primary for j in primary}
    term3 = {mul(z[0], x[1]) for z in secondary for x in adj}
    possible = {a ^ b ^ c for a, b, c in product(term1, term2, term3)}
    assert possible == set(opts) and not possible & {cob(p) for p in pairs}
    return [len(adj), len(primary), len(secondary), sorted(possible)]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = dict(resolution=check_resolution(), counts=check_counts(), words=check_words(),
                split_return_pairs=check_clock(), cyclic_four=check_residue())
    result = json.dumps(data, indent=2, sort_keys=True) + "\n"
    path = Path(__file__).with_name("verify.json")
    if args.write:
        path.write_text(result, encoding="utf-8")
    else:
        assert path.read_text(encoding="utf-8") == result
    print(result, end="")


if __name__ == "__main__":
    main()

