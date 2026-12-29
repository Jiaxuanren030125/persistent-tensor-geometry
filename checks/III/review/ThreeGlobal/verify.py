"""Exact checks of two incoming walks and ordered paths. See REPORT.md.

Run with Python 3.10 or later. No external dependencies.
"""

from itertools import combinations, permutations, product


def paths(steps):
    """Two walks ending on opposite sides. Use even steps throughout."""
    assert steps % 2 == 0
    length = 1 + steps
    n = 2 * length
    # Multiply the three original budgets 1, 2 and 5/3 by 3*(n+1).
    # Tighten every strict separation by one integer unit.
    unit = 3 * (n + 1)
    drop = 5 * (n + 1) + 1
    apex = (length - 1, n - 1)
    infinity = 100 * n * unit
    mat = [[infinity] * n for _ in range(n)]
    for i in range(n):
        mat[i][i] = 0
        if i not in apex:
            mat[i][i + 1] = unit
        for parity, start in enumerate(apex):
            if i != start:
                mat[start][i] = (2 if i % 2 == parity else 3) * unit
    for k in range(n):
        for i in range(n):
            for j in range(n):
                mat[i][j] = min(mat[i][j], mat[i][k] + mat[k][j])
    start = tuple(map(tuple, mat))
    pairs = tuple(sorted(((i, j) for i, j in combinations(range(n), 2)
                          if (i - j) % 2),
                         key=lambda pair: (pair[1] - pair[0], -pair[1])))

    def tighten(a, i, j):
        """Insert p[j] - p[i] <= -drop into a closed distance matrix."""
        assert a[j][i] >= drop and a[i][j] > -drop
        out = []
        for row in a:
            bound = row[i] - drop
            if bound >= row[j]:
                out.append(row)
            else:
                out.append(tuple(min(x, bound + y)
                                 for x, y in zip(row, a[j])))
        return tuple(out)

    visited = 0

    def search(axes, remaining):
        nonlocal visited
        visited += 1
        left = []
        best = None
        for i, j in remaining:
            if any(min(a[i][j], a[j][i]) <= -drop for a in axes):
                continue
            left.append((i, j))
            choices = []
            for k, a in enumerate(axes):
                # A repeated matrix is symmetric under an axis exchange.
                if any(a == b for b in axes[:k]):
                    continue
                if a[j][i] >= drop:
                    choices.append((k, i, j))
                if a[i][j] >= drop:
                    choices.append((k, j, i))
            if not choices:
                return None
            if best is None or len(choices) < len(best):
                best = choices
        if best is None:
            points = list(zip(*(a[0] for a in axes)))
            for i in range(n):
                for j in range(n):
                    assert all(points[j][k] - points[i][k] <= start[i][j]
                               for k in range(3))
            for i, j in pairs:
                assert max(abs(x - y) for x, y in zip(points[i], points[j])) >= drop
            return points
        for k, i, j in best:
            trial = axes[:k] + (tighten(axes[k], i, j),) + axes[k + 1:]
            solution = search(trial, left)
            if solution is not None:
                return solution
        return None

    result = search((start,) * 3, pairs)
    print(f"{steps} steps per walk, {visited} search nodes, feasible = {result is not None}")
    return result


class OrderedPath:
    """Difference bounds on a path of alternating vertices.

    Positions 0 and 2*k-1 play the roles of x_0 and y_k.
    Positions -r,...,-1 and 2*k,...,2*k+s-1 are optional extra positions.
    """

    def __init__(self, k, r=0, s=0, lower=True, upper=True, outer=False, close=False):
        n = 2 * k + r + s
        self.n = n
        self.drop = 5 * (n + 1) + 1
        step = 3 * (n + 1)
        infinity = 100 * n * step
        d = [[infinity] * n for _ in range(n)]

        def put(i, j, weight):
            d[i+r][j+r] = min(d[i+r][j+r], weight * step)

        for i in range(-r, 2 * k + s):
            put(i, i, 0)
            if i + 1 < 2 * k + s:
                put(i, i+1, 1)
            if i % 2 == 0 and lower:
                put(i, 0, 2)
            if i % 2 == 1 and upper:
                put(2*k-1, i, 2)
        for i in range(1, 2*k-1, 2):
            for j in range(i+1, 2*k-1, 2):
                put(j, i, 3)
        if outer:
            # Complementary arc, listed in its forward order.
            arc = list(range(2*k, 2*k+s)) + list(range(-r, 0))
            for h, i in enumerate(arc):
                if i % 2 == 0:
                    for j in arc[h+1:]:
                        if j % 2 == 1:
                            put(i, j, 3)
        if close:
            put(2*k+s-1, -r, 1)
        for h in range(n):
            for i in range(n):
                for j in range(n):
                    d[i][j] = min(d[i][j], d[i][h] + d[h][j])
        self.root = (tuple(map(tuple, d)),) * 3
        self.pairs = [(i, i+p) for p in range(1, n, 2) for i in range(n-p)]

    def insert(self, axes, axis, i, j):
        a = axes[axis]
        if a[j][i] < self.drop:
            return None
        if a[i][j] <= -self.drop:
            return axes
        changed = []
        tail = a[j]
        for row in a:
            cost = row[i] - self.drop
            if cost >= row[j]:
                changed.append(row)
            else:
                changed.append(tuple(min(x, cost+y) for x, y in zip(row, tail)))
        return axes[:axis] + (tuple(changed),) + axes[axis+1:]

    def feasible(self, axes, remaining=None):
        left = []
        choice = None
        for i, j in (self.pairs if remaining is None else remaining):
            if any(a[i][j] <= -self.drop or a[j][i] <= -self.drop for a in axes):
                continue
            left.append((i, j))
            options = []
            for axis, distances in enumerate(axes):
                if distances[j][i] >= self.drop:
                    options.append((axis, i, j))
                if distances[i][j] >= self.drop:
                    options.append((axis, j, i))
            if not options:
                return False
            if choice is None or len(options) < len(choice):
                choice = options
        if choice is None:
            # A finite distance matrix can be read as a point configuration.
            # When there are unreachable pairs, add a common source instead.
            points = [[min(row[i] for row in a) for i in range(self.n)] for a in axes]
            for i, j in self.pairs:
                assert max(abs(x[i] - x[j]) for x in points) >= self.drop
            for i in range(self.n):
                for j in range(self.n):
                    assert all(x[j] - x[i] <= self.root[0][i][j] for x in points)
            return True
        for args in choice:
            trial = self.insert(axes, *args)
            assert trial is not None
            if self.feasible(trial, left):
                return True
        return False

    def words(self, prefix=()):
        """All feasible words with the prescribed initial drop labels."""
        def visit(axes, word):
            i = len(word)
            if i == self.n-1:
                if self.feasible(axes):
                    yield word
                return
            letters = (prefix[i],) if i < len(prefix) else range(3)
            for label in letters:
                trial = self.insert(axes, label, i, i+1)
                if trial is not None:
                    yield from visit(trial, word + (label,))
        return visit(self.root, ())


def verify_ordered_paths():
    example = [(4, 0, 1), (2, 1, 2), (3, -1, 3), (1, 0, 2), (2, -2, 3),
               (2, -1, 1), (3, 0, -1), (1, 1, -2), (2, -1, -1), (0, 0, 0)]
    x, y = example[::2], example[1::2]
    def leq(p, q, budget):
        return all(a <= b + budget for a, b in zip(p, q))
    assert all(leq(q, p, 1) for p, q in zip(example, example[1:]))
    assert all(max(abs(a-b) for a, b in zip(p, q)) >= 2 for p in x for q in y)
    assert all(leq(x[0], p, 2) for p in x) and all(leq(p, y[-1], 2) for p in y)
    assert all(leq(y[i-1], x[j], 3) for j in range(5) for i in range(1, j+1))
    print("Sharp ten-position example passed")
    period = [(1, 5, -1), (-4, 6, 2), (-1, 1, 5), (2, -4, 6),
              (5, -1, 1), (6, 2, -4)]
    example = period + [period[0], (0, 0, 0)]
    x, y = example[::2], example[1::2]
    assert all(leq(q, p, 3) for p, q in zip(example, example[1:]))
    assert all(max(abs(a-b) for a, b in zip(p, q)) >= 5 for p in x for q in y)
    assert all(leq(x[0], p, 6) for p in x) and all(leq(p, y[-1], 6) for p in y)
    assert all(leq(q, p, 9) for p in x for q in y)
    print("Periodic example at separation 5/3 passed")
    # In the first 14 positions, the first two labels differ by the lower
    # bound x_0 <= x_1 + 2. Normalize them to 0,1.
    initial = OrderedPath(7, upper=False)
    assert not list(initial.words((0, 0)))
    reps = set(initial.words((0, 1)))
    states = {tuple(p[i] for i in word)
              for p in permutations(range(3)) for word in reps}
    assert len(reps) == 12 and len(states) == 72
    assert all(word[::-1] not in states for word in states)
    middle = OrderedPath(7, lower=False, upper=False)
    tested = 0
    for word in sorted(reps):
        for extension in product(range(3), repeat=2):
            nxt = word[2:] + extension
            if nxt not in states:
                assert not list(middle.words(nxt))
                tested += 1
    print("First-window representatives")
    print(" ".join("".join(map(str, w)) for w in sorted(reps)))
    print(f"{len(states)} states, {tested} excluded transitions up to symmetry")
    # The only possible small cycle below length 12 has length 6.
    for k in range(1, 4):
        check = OrderedPath(k, s=6-2*k, outer=True, close=True)
        assert not check.feasible(check.root)
    # The short arc cases on cycles of length at least 12.
    choices = [(1, 5, 5, True), (2, 3, 5, True), (3, 3, 3, False),
               (4, 3, 3, False), (5, 1, 1, False), (6, 0, 0, False)]
    for k, r, s, outer in choices:
        if outer:
            assert r+s <= 12-2*k
        check = OrderedPath(k, r, s, outer=outer)
        assert not check.feasible(check.root)
    print("3 six-cycle cases and 6 short-arc cases excluded")


def verify_cycle_algebra():
    """Integer controls of the telescoping identities in Sections 7 and 8."""
    checks = 0
    for m in range(3, 18):
        def diff(i, j):
            return [int(h % m == i % m) - int(h % m == j % m)
                    for h in range(1, m+1)]

        def combine(rows, coeffs):
            return [sum(row[h] * c for row, c in zip(rows, coeffs))
                    for h in range(m)]

        def add(a, b):
            return [x + y for x, y in zip(a, b)]

        for k in range(1, m+1):
            order = [i for i in range(1, m+1) if i != k]
            U = [diff(i, i+1) for i in order]
            for j in range(1, m):
                L = [int(i <= j) - int(k <= j) for i in order]
                assert combine(U, L) == diff(1, j+1)
                checks += 1

        for r in range(m):
            I, J = range(1, r+1), range(r+2, m+1)
            UI = [diff(i, i+1) for i in I]
            ZJ = [diff(j, j-1) for j in J]
            for parameter in (0, 1):
                def R(i, j):
                    return parameter * ((i*i+7*i*j-3*j) % 11 - 5)
                ZI = [add(diff(i, r+1), combine(ZJ, [R(i, j) for j in J]))
                      for i in I]
                UJ = [add(diff(j, 1), combine(UI, [-R(i, j) for i in I]))
                      for j in J]
                for h in range(m):
                    assert combine(UI + UJ, [z[h] for z in ZI + ZJ]) == diff(h+1, h+2)
                checks += 1
    print(f"{checks} exact cycle algebra controls passed")


def verify_grid_paths():
    """Check both orientations of the grid incidence convention."""
    tests = 0
    for m in range(3, 13):
        for r in range(m):
            for mode in range(3):
                U = [[0]*m for _ in range(m)]
                Z = [[0]*m for _ in range(m)]
                for i in range(1, r+1):
                    U[i-1][i-1], U[i][i-1] = 1, -1
                    Z[i-1][i-1] = 1
                for j in range(r+2, m+1):
                    Z[j-1][j-1], Z[j-1][j-2] = 1, -1
                    U[j-1][j-1] = 1
                # The unused index r+1 is left zero in both factors.
                i, j = 1, m
                while (i, j) != (r+1, r+1):
                    vertical = (mode == 0 or (mode == 2 and (i+j) % 2))
                    if j == r+1 or (i < r+1 and vertical):
                        Z[i-1][j-1] = -1
                        i += 1
                    else:
                        U[i-1][j-1] = -1
                        j -= 1
                for i in range(m):
                    for j in range(m):
                        assert sum(U[i][h]*Z[h][j] for h in range(m)) == (
                            int(i == j) - int(i == (j+1) % m))
                tests += 1
    print(f"{tests} grid path controls passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    assert paths(6) is not None
    assert paths(8) is None
    verify_ordered_paths()
    verify_cycle_algebra()
    verify_grid_paths()
