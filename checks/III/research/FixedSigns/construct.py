"""Exact deterministic 4-by-4 bipersistence example for Theorem 4.4.

One box type with unbounded multiplicity, unrestricted signed rank sums.
Rows, the certificate, and decoding all use Python integers. A mask is an
integer whose bit i is one for a negative sign on the i-th comparable pair.
The zero module is allowed. No external packages or data are needed.
"""
from itertools import product
from math import comb, isqrt

GRID = [p for p in product(range(4), repeat=4) if p[0] <= p[2] and p[1] <= p[3]]
ATOMS = [
    sum(1 << i for i, (x, y, u, v) in enumerate(GRID)
        if a <= x and b <= y and u <= c and v <= d)
    for a, b, c, d in GRID
]


def affine_tests():
    """All degree-one leading parity polynomials, from residues modulo four."""
    tests = set()
    for a in ATOMS:
        for b in ATOMS:
            if a == b:
                continue
            # Any primitive difference uses one odd coefficient, placed first.
            for c, d in product((1, 3), range(4)):
                total = c*a.bit_count() + d*b.bit_count()
                if total % 2 == 0:
                    support = a ^ (b if d % 2 else 0)
                    assert support
                    tests.add((support, (total // 2) % 2))
    return sorted(tests)


def success(test, row):
    support, bias = test
    return ((row & support).bit_count() + bias) % 2


def design(tests):
    """Use the smallest length passing the exact binomial union bound."""
    n = 1
    while True:
        target = (n+3)//4
        if len(tests)*sum(comb(n, j) for j in range(target)) < 2**n:
            break
        n += 1
    completed = [0]*len(tests)
    groups = [[] for _ in GRID]
    for i, (support, _) in enumerate(tests):
        # The pessimistic weight 1/2 changes only upon fixing the last bit.
        groups[support.bit_length()-1].append(i)
    rows = []
    for left in reversed(range(n)):
        row = 0
        scores = [comb(left, target-1-k) if k < target else 0 for k in range(n+1)]
        for bit, group in enumerate(groups):
            # The conditional binomial failure probability drops by
            # comb(left, target-1-k) / 2**left if this trial succeeds.
            gain = sum((1-2*success(tests[i], row))*scores[completed[i]] for i in group)
            if gain > 0:
                row |= 1 << bit
            for i in group:
                completed[i] += success(tests[i], row)
        rows.append(row)
    assert min(completed) >= target
    return rows


def certify(rows):
    """Check an independent condition on every primitive two-column residue."""
    columns = [[a.bit_count()-2*(u & a).bit_count() for u in rows] for a in ATOMS]
    low = len(rows)
    for i, a in enumerate(columns):
        for j in range(i, len(columns)):
            b = columns[j]
            # An odd sum has magnitude >= 1 on all rows. For even sums
            # count occurrences of 2 mod 4. Repetitions include singleton tests.
            for c, d in product(range(4), repeat=2):
                if not ((c | d) % 2) or (i == j and (c+d) % 2 == 0):
                    continue
                if (c*a[0]+d*b[0]) % 2:
                    assert all((c*x+d*y) % 2 for x, y in zip(a, b))
                    continue
                low = min(low, sum((c*x+d*y) % 4 == 2 for x, y in zip(a, b)))
    assert 4*low >= len(rows)
    return columns, low


def decode(columns, readings, bad):
    """Readings are integers in quarter units. None denotes known erasure.

    The allowed squared residual is N in quarter units, i.e. an RMS budget
    of 1/4 over the original N rows. Drop the largest 'bad' remaining squares.
    """
    n = len(readings)
    known = [(i, y) for i, y in enumerate(readings) if y is not None]
    t = n-len(known)+2*bad
    # Squared separation >= 1-4*t/n must exceed (2/4)**2.
    if 16*t >= 3*n:
        raise ValueError("The certified radius is insufficient for this budget")
    answer = set()
    radius = isqrt(n)
    for box, col in zip(GRID, columns):
        candidates = {0}
        for i, y in known:
            if not col[i]:
                continue
            # At least one such row must be a genuine inlier for the true box.
            # Its integer residual is bounded by floor(sqrt(n)).
            a, b = 4*abs(col[i]), y if col[i] > 0 else -y
            lo, hi = -((radius-b)//a), (b+radius)//a
            candidates.update(range(max(1, lo), hi+1))
        for count in candidates:
            sq = sorted((y-4*col[i]*count)**2 for i, y in known)
            if sum(sq[:len(known)-bad]) <= n:
                answer.add((box if count else None, count))
    if len(answer) != 1:
        raise ValueError("Inconsistent transcript")
    return answer.pop()


def demo():
    tests = affine_tests()
    rows = design(tests)
    columns, low = certify(rows)
    assert (len(tests), len(rows), low) == (3729, 44, 11)
    assert len(GRID) == len(set(ATOMS)) == 100
    # Fixed unknown offsets, two erased positions and two unmarked replacements.
    for i, c in enumerate(columns):
        for count in (0, 1, 10**80+123):
            obs = [4*count*x+(-1)**(j+i) for j, x in enumerate(c)]
            obs[1] = obs[3] = None
            obs[4], obs[-2] = -10**108, 10**104
            assert decode(columns, obs, bad=2) == (GRID[i] if count else None, count)
    print("100 comparable pairs, 100 possible box types, one active type")
    print(len(tests), "affine tests,", len(rows), "signed readings, minimum count", low)
    print("2 erasures, 2 unknown corruptions, RMS <= 1/4, 300 exact decodes")
    print("first three masks in hexadecimal", *(f"{m:025x}" for m in rows[:3]))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all assertions execute")
    demo()

