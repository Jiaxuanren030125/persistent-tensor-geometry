"""Finite coordinate-label witnesses for the examples in REPORT.md.

Each grid and the test scale are integral. Taking floors preserves the active
endpoint labels, the order and the shifts. Below and above all shifted cuts
one representative per tail suffices. Equality of active labels supplies one
natural isomorphism on the entire tight category for these specific examples.
No general module-isomorphism solver is needed or implemented here.
"""

from itertools import product


def compare(inner, outer):
    assert len(inner) >= len(outer), (inner, outer)
    if len(inner) == len(outer):
        assert inner == outer, (inner, outer)
        return int(bool(inner))
    return 0


def line(m, truncate):
    T, U = 3 * m + 1, 5 * m + 2 if truncate else float("inf")

    def active(side, i, j):
        labels = {"A"} if side * m <= i and j < T else set()
        for k in range(1, (m + 1) // 2):
            if i >= 2 * k - side and j < U:
                labels.update(((k, 0), (k, 1)))
        return labels

    count = positive = 0
    for i in range(-2, 5 * m + 5):
        for j in range(i, 5 * m + 5):
            for side in range(2):
                positive += compare(active(side, i, j), active(1 - side, i - 1, j + 1))
                count += 1
    return count, positive


def monic(m):
    L = m + 2
    full = set(range(1, m + 1))

    def active(side, x, y):
        a = x >= 0 and y >= L
        b = x >= L and y >= 0
        if a:
            return full if b else {1}
        if not b:
            return set()
        t = min(x - L, y)
        if side:
            return set(range(max(1, m + 1 - 2 * ((t + 1) // 2)), m + 1))
        return set(range(1, min(m, 1 + 2 * (t // 2)) + 1))

    count = positive = 0
    for x, y, side in product(range(-2, L + m + 3), range(-2, L + m + 3), range(2)):
        positive += compare(active(side, x, y), active(1 - side, x - 1, y - 1))
        count += 1
    for t in range(m):
        assert 1 not in active(1, L + t, t)
    return count, positive


def plane(k, mode):
    D = 4 * k + (2 if mode == "both-odd" else 0)
    L = 2 * (D + 1) + 1

    def active(side, x, y, z):
        # The top endpoint's second coordinate does not affect survival.
        if side:
            labels = {"A"} if x >= 1 and y >= L + 1 and z < L + D + 1 else set()
        else:
            labels = {"A"} if ((x >= 0 and y >= L) or (x >= L and y >= 0)) and z < L + D else set()
        for i in range(1, k + 1):
            width_offset = 2 * i - side
            if x >= L + width_offset and y >= side and z < L + D - width_offset:
                labels.add((i, 0))
                if not (mode == "both-even" and side and i == k):
                    labels.add((i, 1))
        if mode == "both-even" and not side and x >= L + 2*k and y >= L and z < L + D:
            labels.add("extra")
        return labels

    count = positive = 0
    bounds = [0, 0]
    for i, j, side in product(range(-2, L + D + 4), (-2, 0, 1, 2, L-1, L, L+1, L+2), range(2)):
        bounds[side] = max(bounds[side], len(active(side, i, j, i)))
        for z in range(i, L + D + 4):
            inner = active(side, i, j, z)
            outer = active(1-side, i-1, j-1, z+1)
            if mode == "both-even" and inner and len(inner) == len(outer):
                # Two classes of positive vertices. The inequality on the
                # first coordinate rules out low -> high arrows, and the
                # second coordinate rules out high -> low arrows.
                if side and j < L + 1:
                    assert i >= L + 2*k-1 and z < L + 2*k+1
                    inner.remove((k, 0))
                    inner.add("A")
                elif side:
                    assert i < L + 1
                else:
                    assert j >= L + 2 and i < L + 2*k
            try:
                positive += compare(inner, outer)
            except AssertionError as exc:
                raise AssertionError((k, mode, i-L, j, z-L, side, exc.args)) from exc
            count += 1
    expected = {"one-odd": [2*k-1, 2*k+1], "both-odd": [2*k+1]*2,
                "both-even": [2*k]*2}[mode]
    assert bounds == expected, (bounds, expected)
    for t in range(D + 1):
        assert "A" in active(0, 0, L, 2*t)
        assert "A" not in active(1, L+t, t, L+t)
        assert t == 0 or "A" in active(1, t, L+t, L+t)
    return count, positive


def run():
    examples = {
        "line": [line(m, tr) for m in range(1, 12, 2) for tr in (False, True)],
        "monic": [monic(m) for m in range(1, 12, 2)],
    }
    for mode in ("one-odd", "both-odd", "both-even"):
        examples[mode] = [plane(k, mode) for k in range(int(mode != "both-odd"), 6)]
    for name, results in examples.items():
        print(name, len(results), "examples,", sum(x for x, _ in results),
              "tests,", sum(y for _, y in results), "positive equalities")


if __name__ == "__main__":
    run()
