"""Small commuting grids over Q or F2. Matrices act on column vectors."""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

if __package__:
    from .binary_f2 import corners
else:
    from binary_f2 import corners


def rational(x):
    if isinstance(x, bool) or not isinstance(x, (int, str, F)):
        raise ValueError("Use integers, rational strings or Fraction instances")
    return F(x)


def scalar(x, binary):
    return x % 2 if binary else x


def nonzero(A):
    # A zero map of any shape is stored as (). Shapes are given by the vertices.
    return A if any(map(any, A)) else ()


def compose(A, B, binary):
    if not A or not B:
        return ()
    cols = tuple(zip(*B))
    return nonzero(tuple(tuple(scalar(sum(a * b for a, b in zip(row, col)), binary)
                               for col in cols) for row in A))


def identity(n):
    return tuple(tuple(int(i == j) for i in range(n)) for j in range(n))


def rref(rows, binary):
    rows = [list(row) for row in rows if any(row)]
    if not rows:
        return (), ()
    pivots = []
    for j in range(len(rows[0])):
        i = len(pivots)
        k = next((k for k in range(i, len(rows)) if rows[k][j]), None)
        if k is None:
            continue
        rows[i], rows[k] = rows[k], rows[i]
        if not binary:
            den = F(rows[i][j])
            rows[i] = [x / den for x in rows[i]]
        for k in range(len(rows)):
            if k != i and rows[k][j]:
                m = rows[k][j]
                rows[k] = [scalar(y - m * x, binary) for x, y in zip(rows[i], rows[k])]
        pivots.append(j)
        if len(pivots) == len(rows):
            break
    return tuple(map(tuple, rows[:len(pivots)])), tuple(pivots)


def image_basis(A, binary):
    # The pivot rows of this column basis form an identity matrix.
    rows, pivots = rref(zip(*A), binary)
    return tuple(zip(*rows)), pivots


def add(poly, term, value, binary):
    x = scalar(poly.get(term, 0) + value, binary)
    if x:
        poly[term] = x
    else:
        poly.pop(term, None)


def multiply(P, Q, binary):
    """Sparse polynomial product. Over F2 reduce x_i^2 = x_i as functions."""
    result = {}
    for u, a in P.items():
        for v, b in Q.items():
            w = tuple(sorted(set(u + v) if binary else u + v))
            add(result, w, a * b, binary)
    return result


def determinant(matrix, binary):
    @lru_cache(maxsize=None)
    def minor(cols):
        if not cols:
            return {(): 1}
        row = matrix[len(matrix) - len(cols)]
        out = {}
        for pos, j in enumerate(cols):
            if row[j]:
                term = multiply(row[j], minor(cols[:pos] + cols[pos + 1:]), binary)
                for w, x in term.items():
                    add(out, w, -x if pos % 2 else x, binary)
        return out

    return minor(tuple(range(len(matrix))))


@dataclass
class Sample:
    dims: dict
    arrows: dict
    binary: bool

    def isomorphic(self, other, direct=False):
        """Use the F2 radical criterion or a determinant test on natural maps."""
        if self.binary != other.binary:
            raise ValueError("Samples must use the same field")
        if self.dims != other.dims or self.arrows.keys() != other.arrows.keys():
            return False
        if self.arrows == other.arrows:
            return True
        if self.binary and not direct:
            a, b, x, y = corners(self, other)
            if x != y or a + b < x + y:
                raise ArithmeticError("Invalid corner dimensions")
            return a + b == x + y
        active = sorted({v for edge in self.arrows for v in edge})
        coord = [(v, i, j) for v in active
                 for i in range(self.dims[v]) for j in range(self.dims[v])]
        idx = {a: k for k, a in enumerate(coord)}
        equations = []
        for (u, v), A in self.arrows.items():
            B = other.arrows[u, v]
            # P_v A = B P_u for each labelled arrow.
            for i, row in enumerate(B):
                for j, col in enumerate(zip(*A)):
                    eq = [0] * len(coord)
                    for k, x in enumerate(col):
                        eq[idx[v, i, k]] = x
                    for k, x in enumerate(row):
                        eq[idx[u, k, j]] = scalar(-x, self.binary)
                    equations.append(eq)
        rows, pivots = rref(equations, self.binary)
        free = sorted(set(range(len(coord))) - set(pivots))
        forms = {i: {(i,): 1} for i in free}
        for p, row in zip(pivots, rows):
            forms[p] = {(i,): scalar(-row[i], self.binary) for i in free if row[i]}

        common = {(): 1}
        for v in active:
            indices = range(self.dims[v])
            P = [[forms[idx[v, i, j]] for j in indices] for i in indices]
            det = determinant(P, self.binary)
            if not det:
                return False
            # Over Q, a product of nonzero polynomials is nonzero somewhere.
            # Over F2 the product must be tested on the same assignment.
            if self.binary:
                common = multiply(common, det, True)
                if not common:
                    return False
        return True


def step(v, axis):
    return v[:axis] + (v[axis] + 1,) + v[axis + 1:]


class Diagram:
    """Finite rectangular grid, zero outside the supplied half-open cells."""

    def __init__(self, shape, obj, field):
        self.binary = field == "F2"
        self.dims = {}
        self.arrows = {}
        self.paths = {}

        def vertex(v):
            if len(v) != len(shape) or any(type(i) is not int or not 0 <= i < n
                                           for i, n in zip(v, shape)):
                raise ValueError("Invalid cell index")
            return tuple(v)

        def entry(x):
            if self.binary:
                if type(x) is not int or x not in (0, 1):
                    raise ValueError("F2 entries must be 0 or 1")
                return x
            return rational(x)

        for *v, n in obj["nodes"]:
            v = vertex(v)
            if v in self.dims or type(n) is not int or n <= 0:
                raise ValueError("List each nonzero cell once with positive dimension")
            self.dims[v] = n
        seen = set()
        for u, v, A in obj.get("arrows", []):
            u, v = vertex(u), vertex(v)
            if (u, v) in seen or u not in self.dims or v not in self.dims or not any(
                    step(u, i) == v for i in range(len(shape))):
                raise ValueError("Arrows must be unique covers between listed cells")
            seen.add((u, v))
            if len(A) != self.dims[v] or any(len(row) != self.dims[u] for row in A):
                raise ValueError("Arrow shape must be target dimension by source dimension")
            A = nonzero(tuple(tuple(map(entry, row)) for row in A))
            if A:
                self.arrows[u, v] = A
        if len(shape) == 2:
            for u in self.dims:
                p, q = step(u, 0), step(u, 1)
                v = step(p, 1)
                if v in self.dims:
                    def route(a):
                        return compose(self.arrows.get((a, v)), self.arrows.get((u, a)),
                                       self.binary)
                    if route(p) != route(q):
                        raise ValueError(f"Noncommuting square starting at {u}")

    def path(self, u, v):
        if any(a > b for a, b in zip(u, v)):
            raise ValueError("Structure maps require comparable cells")
        if (u, v) in self.paths:
            return self.paths[u, v]
        if u not in self.dims or v not in self.dims:
            return ()
        w = u
        A = identity(self.dims[u])
        for i, n in enumerate(v):
            while A and w[i] < n:
                nxt = step(w, i)
                A = compose(self.arrows.get((w, nxt)), A, self.binary)
                w = nxt
        self.paths[u, v] = A
        return A

    def image(self, keys):
        """Build the induced maps of the eroded, compressed lattice sample."""
        spaces, arrows = {}, {}
        for item in product(*(enumerate(key) for key in keys)):
            v = tuple(j for j, _ in item)
            lo, hi = zip(*(pair for _, pair in item))
            basis, pivots = image_basis(self.path(lo, hi), self.binary)
            if pivots:
                spaces[v] = hi, basis, pivots
        dims = {v: len(p) for v, (_, _, p) in spaces.items()}
        for u, (p, basis, _) in spaces.items():
            for i in range(len(keys)):
                v = step(u, i)
                if v in spaces:
                    q, target, pivots = spaces[v]
                    moved = compose(self.path(p, q), basis, self.binary)
                    if moved:
                        induced = tuple(moved[j] for j in pivots)
                        if compose(target, induced, self.binary) != moved:
                            raise ArithmeticError("Transport left the target image")
                        arrows[u, v] = induced
        return Sample(dims, arrows, self.binary)
