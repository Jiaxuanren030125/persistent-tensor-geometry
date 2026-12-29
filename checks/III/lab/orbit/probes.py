"""Expanded covariant rank probes on the four anchors and the common top.

Every matrix is represented by its sparse columns. No multiplication operator
is available to the query builder. It can only combine the structure arrows.
"""

from dataclasses import dataclass
from functools import cache
from itertools import product
from math import prod
from random import Random

from finite import digits


TOP = 4


def accumulate(F, col, i, a):
    v = F.add[col.get(i, 0)][a]
    if v:
        col[i] = v
    else:
        col.pop(i, None)


@dataclass(frozen=True)
class Matrix:
    nrows: int
    cols: tuple  # each column is a tuple of (row, nonzero value) pairs

    @property
    def ncols(self):
        return len(self.cols)

    @property
    def cost(self):
        return self.nrows + self.ncols

    @staticmethod
    def dense(rows):
        rows = tuple(rows)
        if any(len(row) != len(rows[0]) for row in rows):
            raise ValueError("Ragged matrix.")
        return Matrix(len(rows), tuple(
            tuple((i, v) for i, v in enumerate(col) if v) for col in zip(*rows)
        ))

    def rank(self, F):
        """Independent column elimination for each completed matrix."""
        pivots = {}
        if F.order == 2:
            for entries in self.cols:
                v = sum(1 << i for i, _ in entries)
                while v:
                    i = v.bit_length() - 1
                    if i not in pivots:
                        pivots[i] = v
                        break
                    v ^= pivots[i]
        else:
            for entries in self.cols:
                col = dict(entries)
                while col:
                    i = max(col)
                    if i not in pivots:
                        scale = F.mul[F.inv[col[i]]]
                        pivots[i] = tuple((j, scale[v]) for j, v in col.items())
                        break
                    scale = F.mul[F.neg[col[i]]]
                    for j, v in pivots[i]:
                        accumulate(F, col, j, scale[v])
        return len(pivots)


@cache
def identity(n):
    return Matrix(n, tuple(((i, 1),) for i in range(n)))


def compose(F, A, B):
    if A.ncols != B.nrows:
        raise ValueError("Incompatible dimensions.")
    columns = []
    for col in B.cols:
        out = {}
        for j, x in col:
            for i, y in A.cols[j]:
                accumulate(F, out, i, F.mul[x][y])
        columns.append(tuple(out.items()))
    return Matrix(A.nrows, tuple(columns))


def companion(F, f):
    """Multiplication by z on the ordered basis 1,z,... modulo monic f."""
    n = len(f) - 1
    if n < 1 or f[-1] != 1:
        raise ValueError("Use a monic polynomial of positive degree.")
    last = tuple((i, F.neg[c]) for i, c in enumerate(f[:-1]) if c)
    return Matrix(n, tuple(((i+1, 1),) for i in range(n-1)) + (last,))


def arms(T):
    """Four labelled inclusion matrices of a configuration with operator T."""
    n = T.nrows
    if n != T.ncols:
        raise ValueError("T must be square.")
    a = tuple(((i, 1),) for i in range(n))
    b = tuple(((n+i, 1),) for i in range(n))
    c = tuple(x + y for x, y in zip(a, b))
    d = tuple(x + tuple((n+i, t) for i, t in col) for x, col in zip(a, T.cols))
    return tuple(Matrix(2*n, cols) for cols in (a, b, c, d))


def change_bases(F, arrows, seed):
    """Change the top basis once and the four arm bases independently."""
    rng = Random(seed)

    def invertible(n):
        rows = [[int(i == j) for j in range(n)] for i in range(n)]
        if n > 1:
            for _ in range(4*n):
                i, j = rng.sample(range(n), 2)
                scale = F.mul[rng.randrange(1, F.order)]
                rows[i] = [F.add[a][scale[b]] for a, b in zip(rows[i], rows[j])]
        rng.shuffle(rows)
        return Matrix.dense(rows)

    top = invertible(arrows[0].nrows)
    return tuple(compose(F, top, compose(F, A, invertible(A.ncols))) for A in arrows)


def tensor(F, factors, perm):
    """Kronecker product after permutation. Output slot i sees input perm[i]."""
    k = len(perm)
    sizes = [0] * k
    for A, j in zip(factors, perm):
        sizes[j] = A.ncols
    cols = []
    for source in product(*(range(n) for n in sizes)):
        entries = []
        factors_at_source = [A.cols[source[j]] for A, j in zip(factors, perm)]
        for coords in product(*factors_at_source):
            row, value = 0, 1
            for A, (i, a) in zip(factors, coords):
                row = row * A.nrows + i
                value = F.mul[value][a]
            entries.append((row, value))
        cols.append(tuple(entries))
    return Matrix(prod(A.nrows for A in factors), tuple(cols))


def offsets(sizes):
    result = [0]
    for width in sizes:
        result.append(result[-1] + width)
    return result


@dataclass(frozen=True)
class Probe:
    field: object
    order: int
    inputs: tuple
    outputs: tuple
    terms: tuple  # (row, column, coefficient, permutation)

    def __post_init__(self):
        if self.order < 1:
            raise ValueError("Tensor order must be positive.")
        for tup in self.inputs + self.outputs:
            if len(tup) != self.order or any(t not in range(TOP+1) for t in tup):
                raise ValueError("Invalid grade tuple.")
        for r, c, a, perm in self.terms:
            if not (0 <= r < len(self.outputs) and 0 <= c < len(self.inputs)):
                raise ValueError("Invalid block address.")
            if not 0 <= a < self.field.order or sorted(perm) != list(range(self.order)):
                raise ValueError("Invalid coefficient or permutation.")
            for i, j in enumerate(perm):
                if self.outputs[r][i] not in (TOP, self.inputs[c][j]):
                    raise ValueError("Incomparable grades in this slot.")

    def dimensions(self, sizes):
        def total(tuples):
            return sum(prod(sizes[t] for t in tup) for tup in tuples)
        return total(self.inputs), total(self.outputs)

    def restrict(self, F):
        """Replace coefficients by multiplication matrices over the base F."""
        E = self.field
        if E is F:
            return self
        if E.base is not F:
            raise ValueError("Expected a direct extension of the ground field.")
        e = E.degree

        def copies(tuples):
            return tuple(tup for tup in tuples for _ in range(e))

        terms = []
        for r, c, a, perm in self.terms:
            for i, j, v in multiplication_entries(E, a):
                terms.append((e*r+i, e*c+j, v, perm))
        return Probe(F, self.order, copies(self.inputs), copies(self.outputs), tuple(terms))

    def to_top(self):
        """Postcompose each output with its injection into the all-top tuple."""
        outputs = ((TOP,) * self.order,) * len(self.outputs)
        return Probe(self.field, self.order, self.inputs, outputs, self.terms)


@cache
def multiplication_entries(E, a):
    q, e = E.base.order, E.degree
    return tuple((i, j, v) for j in range(e)
                 for i, v in enumerate(digits(E.mul[a][q**j], q, e)) if v)


class Builder:
    """A formal list of variables and equations, with no access to T."""

    def __init__(self, field, k):
        self.field, self.k = field, k
        self.inputs, self.outputs, self.terms = [], [], []
        self.plain = tuple(range(k))

    def grade(self, slot, arm):
        return tuple(arm if i == slot else 0 for i in range(self.k))

    def var(self, slot=None, arm=0):
        self.inputs.append(self.grade(slot, arm))
        return len(self.inputs) - 1

    def equation(self, entries, slot=None):
        """Entries are (variable, scalar) or (variable, scalar, permutation)."""
        r = len(self.outputs)
        self.outputs.append(self.grade(slot, TOP))
        for item in entries:
            c, a = item[:2]
            perm = self.plain if len(item) == 2 else item[2]
            if a:
                self.terms.append((r, c, a, perm))

    def step(self, u, slot):
        """Implement v = T_slot u using two top equations and three extra arms."""
        v = self.var()
        w, z, d = (self.var(slot, i) for i in (1, 3, 2))
        minus_one = self.field.neg[1]
        self.equation(((u, 1), (w, 1), (z, minus_one)), slot)
        self.equation(((v, 1), (w, 1), (d, minus_one)), slot)
        return v

    def finish(self):
        return Probe(self.field, self.k, tuple(self.inputs), tuple(self.outputs),
                     tuple(self.terms))


class RankOracle:
    """The owner of the hidden arrow matrices. Only rank() goes to the decoder."""

    def __init__(self, F, arrows):
        if len(arrows) != 4 or len({A.nrows for A in arrows}) != 1:
            raise ValueError("Expected four maps to a common space.")
        self.F, self.arrows = F, arrows
        self.sizes = tuple(A.ncols for A in arrows) + (arrows[0].nrows,)
        self.blocks = {}

    def block(self, src, dst, perm):
        key = (src, dst, perm)
        if key not in self.blocks:
            factors = []
            for i, j in enumerate(perm):
                a, b = src[j], dst[i]
                factors.append(identity(self.sizes[a]) if a == b else self.arrows[a])
            self.blocks[key] = tensor(self.F, factors, perm)
        return self.blocks[key]

    def expand(self, probe):
        if probe.field is not self.F:
            raise ValueError("Probe and oracle fields differ. Restrict scalars first.")
        src = offsets(prod(self.sizes[x] for x in t) for t in probe.inputs)
        dst = offsets(prod(self.sizes[x] for x in t) for t in probe.outputs)
        cols = [{} for _ in range(src[-1])]
        for r, c, a, perm in probe.terms:
            block = self.block(probe.inputs[c], probe.outputs[r], perm)
            scale = self.F.mul[a]
            for j, entries in enumerate(block.cols, src[c]):
                for i, b in entries:
                    accumulate(self.F, cols[j], dst[r] + i, scale[b])
        return Matrix(dst[-1], tuple(tuple(col.items()) for col in cols))

    def rank(self, probe):
        return self.expand(probe).rank(self.F)
