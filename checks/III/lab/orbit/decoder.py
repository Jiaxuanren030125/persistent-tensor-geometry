"""Decode a hidden irreducible over a small finite field from actual ranks.

Example: python -B decoder.py --q 2 --f 1,1,0,1 --k 2 --method hash
"""

import argparse
from dataclasses import dataclass
from functools import cache

from finite import digits, extension, field, from_roots, irreducibles
from probes import Builder, RankOracle, arms, change_bases, companion


def unit(m, i):
    return tuple(int(i == j) for j in range(m))


@cache
def trace_coefficients(F, m):
    """Table of inverse trace pairing. Built without the hidden polynomial."""
    E = extension(F, m)
    lookup = {}
    for u in range(E.order):
        if m == 1:
            row = (u,)
        else:
            row = tuple(E.trace(E.mul[u][F.order**i]) for i in range(m))
        lookup[row] = u
    if len(lookup) != E.order:
        raise ArithmeticError("Degenerate trace pairing.")
    return lookup


def chunks(m, k):
    if not 1 <= k <= m:
        raise ValueError("Expect 1 <= k <= extension degree.")
    a, b = divmod(m, k)
    return tuple(a + (i < b) for i in range(k))


def compile_count(F, m, k, filters, cyclic=False):
    """A filter is (ground-field row of length m, prescribed scalar).

    Return an extension-coefficient probe. Call .restrict(F) before sending
    it to the ground-field oracle. The optional closing equation is for
    testing the regular case with repeated or nondiagonalizable eigenvalues.
    """
    E, q = extension(F, m), F.order
    lengths = chunks(m, k)
    B = Builder(E, k)
    v = B.var()
    powers = []
    for i, s in enumerate(lengths):
        row = [v]
        for _ in range(q**s):
            row.append(B.step(row[-1], i))
        powers.append(row)

    for i in range(k-1 + int(cyclic)):
        B.equation(((powers[(i+1) % k][1], 1), (powers[i][-1], E.neg[1])))

    lookup = trace_coefficients(F, m)
    for linear_form, d in filters:
        if linear_form not in lookup or not 0 <= d < q:
            raise ValueError("Invalid linear functional or value.")
        u = lookup[linear_form]
        entries = [(v, E.neg[d])]
        for i, s in enumerate(lengths):
            for a in range(s):
                entries.append((powers[i][q**a], u))
                u = E.power(u, q)
        B.equation(entries)
    return B.finish()


@dataclass
class Budget:
    queries: int = 0
    cost: int = 0
    largest: tuple = (0, 0)

    def charge(self, src, dst):
        self.queries += 1
        self.cost += src + dst
        if src + dst > sum(self.largest):
            self.largest = src, dst


class Counter:
    """The observer knows dimensions and the ground field. ask returns one rank."""

    def __init__(self, F, n, k, ask, m=None, cyclic=False):
        self.F, self.n, self.k, self.ask = F, n, k, ask
        self.m = n if m is None else m
        self.cyclic = cyclic
        self.budget = Budget()

    def count(self, filters):
        P = compile_count(self.F, self.m, self.k, filters, self.cyclic).restrict(self.F)
        # Use model dimensions even if ask realizes a larger raw measurement.
        src, dst = P.dimensions((self.n,)*4 + (2*self.n,))
        self.budget.charge(src, dst)
        rank = self.ask(P)
        if not isinstance(rank, int) or not 0 <= rank <= min(src, dst):
            raise ValueError("Invalid rank.")
        count, remainder = divmod(src - rank, self.m)
        if remainder or (not self.cyclic and count > self.n):
            raise ValueError("Unexpected nullity for this promise.")
        return count


def hash_schedule(F, n, m):
    """Yield every bucket and every refinement in a fixed order."""
    q, r = F.order, 1
    while q**r <= n*(n-1)*(m-1)//2:
        r += 1
    D = extension(F, r)
    for a in range(D.order):
        columns = [digits(D.power(a, i), q, r) for i in range(m)]
        rows = tuple(zip(*columns))
        for d in range(D.order):
            bucket = tuple(zip(rows, digits(d, q, r)))
            yield (a, d, None, None), bucket
            for i in range(m):
                for c in range(q):
                    yield (a, d, i, c), bucket + ((unit(m, i), c),)


def hashed_roots(counter):
    """Decode only after all prescribed measurements have been made."""
    F, n, m = counter.F, counter.n, counter.m
    q = F.order
    table = {key: counter.count(filters) for key, filters in hash_schedule(F, n, m)}
    buckets = {}
    for (a, d, i, c), count in table.items():
        if i is None:
            buckets.setdefault(a, [])
            if count:
                buckets[a].append(d)
            for j in range(m):
                if sum(table[a, d, j, b] for b in range(q)) != count:
                    raise ValueError("Inconsistent bucket refinements.")
    a = max(buckets, key=lambda b: len(buckets[b]))
    if not counter.cyclic and len(buckets[a]) != n:
        raise ValueError("No separating hash.")
    xs = []
    for d in buckets[a]:
        if not counter.cyclic and table[a, d, None, None] != 1:
            raise ValueError("Expected singleton buckets.")
        x = 0
        for i in range(m):
            hits = [c for c in range(q) if table[a, d, i, c]]
            if len(hits) != 1:
                raise ValueError("Coordinate is ambiguous.")
            x += hits[0] * q**i
        xs.append(x)
    return tuple(sorted(xs)), a


def prefix_roots(counter):
    """An adaptive variant that keeps all and only positive prefixes."""
    q, m = counter.F.order, counter.m
    prefixes = [()]
    for i in range(m):
        keep = []
        for prefix in prefixes:
            for c in range(q):
                new = prefix + (c,)
                if counter.count(tuple((unit(m, j), d) for j, d in enumerate(new))):
                    keep.append(new)
        prefixes = keep
    return tuple(sorted(sum(c*q**i for i, c in enumerate(v)) for v in prefixes))


@dataclass(frozen=True)
class Result:
    polynomial: tuple
    roots: tuple
    hash_point: int | None
    budget: Budget


def recover(F, n, k, ask, method="hash"):
    """The only hidden-input dependent operation here is ask(probe) -> int."""
    if n < 2 or not 1 <= k <= n:
        raise ValueError("Expect n >= 2 and 1 <= k <= n.")
    E = extension(F, n)
    counter = Counter(F, n, k, ask)
    if method == "hash":
        xs, a = hashed_roots(counter)
    elif method == "prefix":
        xs, a = prefix_roots(counter), None
    else:
        raise ValueError("Unknown recovery method.")
    if len(xs) != n or len(set(xs)) != n:
        raise ValueError("The promise requires n distinct roots.")
    orbit = {E.power(xs[0], F.order**i) for i in range(n)}
    if orbit != set(xs):
        raise ValueError("The decoded roots do not form a single Frobenius orbit.")
    f = from_roots(E, xs)
    if any(c >= F.order for c in f):
        raise ArithmeticError("Decoded polynomial outside the ground field.")
    return Result(f, xs, a, counter.budget)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--q", type=int, default=2, help="ground field size")
    parser.add_argument("--f", default="1,1,0,1", help="monic irreducible, constant first")
    parser.add_argument("--k", type=int, default=2, help="tensor order")
    parser.add_argument("--method", choices=("prefix", "hash"), default="hash")
    parser.add_argument("--seed", type=int, default=29, help="invertible basis changes")
    args = parser.parse_args()
    try:
        F = field(args.q)
        target = tuple(int(c) for c in args.f.split(","))
        n = len(target) - 1
        E = extension(F, n)
        if n < 2 or target not in irreducibles(F, n):
            raise ValueError("Use an irreducible monic polynomial of degree at least 2.")
        # This is a demonstration with explicitly allocated matrices.
        lengths = chunks(n, args.k)
        src = n**(args.k+1) * (1 + 4*sum(F.order**s for s in lengths))
        if src > 25000:
            raise ValueError("This demo caps explicit matrices at 25,000 input columns.")
        oracle = RankOracle(F, change_bases(F, arms(companion(F, target)), args.seed))
        result = recover(F, n, args.k, oracle.rank, args.method)
    except ValueError as e:
        parser.error(str(e))
    if result.polynomial != target:
        raise RuntimeError("Decoded polynomial differs from the hidden polynomial.")
    print(f"q={F.order}, n={n}, k={args.k}, method={args.method}")
    print("Auxiliary field modulus (constant first):", E.modulus)
    if result.hash_point is not None:
        print("Separating hash point:", result.hash_point)
    print("Recovered roots (base-q encodings):", result.roots)
    print("Decoded coefficients (constant first):", result.polynomial)
    print("Ground-field rank queries:", result.budget.queries)
    print("Total expanded dimension:", result.budget.cost)
    print("Largest (input, output) dimensions:", result.budget.largest)
    print("Verified against the hidden polynomial.")


if __name__ == "__main__":
    main()
