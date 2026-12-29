"""Exact arithmetic checks for the positive-line and lower-tail arguments.

The matching routine minimizes over all partial matchings of two small finite
barcodes. The time arrays use integer scaling, with costs in half-time units.
This program checks the proof transformations, not full arrangement traversal.
"""

from functools import lru_cache
from random import Random


def cost2(A, B):
    @lru_cache(None)
    def search(i, taken):
        if i == len(A):
            return max((b-a for j, (a, b) in enumerate(B) if not (taken >> j) & 1),
                       default=0)
        a, b = A[i]
        best = max(b-a, search(i+1, taken))
        for j, (c, d) in enumerate(B):
            if not (taken >> j) & 1:
                best = min(best, max(2*abs(a-c), 2*abs(b-d), search(i+1, taken | (1 << j))))
        return best
    return search(0, 0)


def after(bars, time):
    return tuple(sorted((max(s, time), t) for s, t in bars if t > time))


def box_pairs():
    # A collapsed axis can carry features past its final cut. Represent such
    # intervals by omitting its upper constraint in barcode_infinite_axis.
    rnd = Random(14873)

    def barcode_infinite_axis(boxes, alpha, beta):
        bars = []
        for box in boxes:
            s = max(a*l+b for a, b, (l, u) in zip(alpha, beta, box))
            t = min(a*u+b for a, b, (l, u) in zip(alpha, beta, box) if u is not None)
            if s < t:
                bars.append((s, t))
        return tuple(sorted(bars))

    nonzero = increased = 0
    for rep in range(2000):
        d = 2+rep % 4
        # Directions scaled by 8. Coordinate zero stays positive and kills
        # every interval by its last cut, so all slice intervals are finite.
        alpha = [8, 0] + [rnd.randrange(9) for _ in range(d-2)]
        beta = [0] + [rnd.randint(-26, 2) for _ in range(d-1)]
        boundary = max(b for a, b in zip(alpha, beta) if a == 0)
        moved_a = [a or 8 for a in alpha]
        moved_b = [b if a else b-8*5 for a, b in zip(alpha, beta)]
        def boxes():
            return [[(rnd.randint(-5, -1), rnd.randint(1, 5) if i == 0 or rnd.randrange(4) == 0
                      else None) for i in range(d)] for _ in range(rnd.randint(1, 5))]
        A, B = boxes(), boxes()
        orig = [barcode_infinite_axis(V, alpha, beta) for V in [A, B]]
        moved = [barcode_infinite_axis(V, moved_a, moved_b) for V in [A, B]]
        assert [after(z, boundary) for z in moved] == orig
        d0, d1 = cost2(*orig), cost2(*moved)
        assert d0 <= d1
        nonzero += d0 > 0
        increased += d1 > d0
        # A perturbation of the event times by at most one time unit leads
        # to a change of at most two in the ordinary bottleneck cost.
        perturbed_b = [b + rnd.choice([-1, 0, 1]) for b in beta]
        new_cost = cost2(*(barcode_infinite_axis(V, alpha, perturbed_b) for V in [A, B]))
        assert abs(new_cost-d0) <= 4
    print("2000 collapsed pairs,", nonzero, "positive costs,", increased, "strict increases")


def tails():
    checked = 0
    for n in range(1, 13):
        for a in range(1, n+1):
            for b in range(1, n+1):
                if max(a, b) != n:
                    continue
                for start in range(-2*n, 3*n+1):
                    s, t = (min(2*b, max(0, u)) for u in (start, start+a))
                    bars = tuple(z for z in ((s, 2*b), (0, t)) if z[0] < z[1])
                    assert cost2(((0, 2*b),), bars) < 2*n
                    checked += 1
    for n in range(3, 101):
        assert cost2(((0, 2*n),), ((n-1, 2*n), (0, n+1))) == 2*(n-1)
    print(checked, "positive-line lower-tail samples and 98 approaching the supremum")


if __name__ == "__main__":
    box_pairs()
    tails()
