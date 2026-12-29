"""Small arbitrary F_2 diagrams and a direct, independent interleaving oracle.

Matrices are tuples of columns, each an integer bit mask (row zero first).
Linear equations in unknown entries are bit masks too, with bit 0 constant.
The searches are exact but have exponential worst-case complexity.
"""

from itertools import product

if __package__:
    from .windows import Grid, bits, breakpoints, le, least_true, rational
else:
    from windows import Grid, bits, breakpoints, le, least_true, rational


def apply(matrix, vector):
    out = 0
    for i in bits(vector):
        out ^= matrix[i]
    return out


def mul(b, a):
    return tuple(apply(b, x) for x in a)


def identity(n):
    return tuple(1 << i for i in range(n))


def _reduce(pivots, x, y=0):
    while x:
        pos = x.bit_length()
        if pos not in pivots:
            break
        col, coeff = pivots[pos]
        x ^= col
        y ^= coeff
    return x, y


class Span:
    """Coordinates in a basis of the image, and a kernel witness if present."""

    def __init__(self, cols):
        self.pivots = {}
        self.kernel = 0
        basis = []
        for i, col in enumerate(cols):
            x, y = _reduce(self.pivots, col)
            if x:
                self.pivots[x.bit_length()] = (x, y ^ (1 << len(basis)))
                basis.append(col)
            elif not self.kernel:
                # This is the first dependent column. Earlier columns form a basis.
                self.kernel = y | (1 << i)
        self.basis = tuple(basis)

    def coordinates(self, x):
        residual, coords = _reduce(self.pivots, x)
        if residual:
            raise ValueError("outside target image")
        return coords


class Binary(Grid):
    """Grid with dimensions and covering matrices indexed by grid labels."""

    def __init__(self, axes, dims, arrows):
        super().__init__(axes)
        self.dims = dict(dims)
        self.arrows = {}
        vertices = set(self.indices())
        edges = set(self.covers())
        if not self.dims.keys() <= vertices or not arrows.keys() <= edges:
            raise ValueError("invalid grade or non-cover arrow")
        if any(type(n) is not int or n < 0 for n in self.dims.values()):
            raise ValueError("invalid dimension")
        for p, q in edges:
            a = tuple(arrows.get((p, q), (0,) * self.dim(p)))
            if len(a) != self.dim(p) or any(type(x) is not int or x < 0 or
                                             x.bit_length() > self.dim(q) for x in a):
                raise ValueError("invalid matrix")
            self.arrows[p, q] = a
        # Adjacent swaps generate all monotone paths with prescribed endpoints.
        for p, q in edges:
            i = next(j for j in range(self.d) if p[j] < q[j])
            for j in range(i + 1, self.d):
                u = p[:j] + (p[j] + 1,) + p[j + 1:]
                v = q[:j] + (q[j] + 1,) + q[j + 1:]
                if u in vertices and mul(self.arrows[q, v], self.arrows[p, q]) != (
                        mul(self.arrows[u, v], self.arrows[p, u])):
                    raise ValueError("noncommutative square")
        self._matrices, self._images = {}, {}

    @classmethod
    def from_intervals(cls, module):
        labels = {p: list(bits(mask)) for p, mask in module.mask.items()}
        dims = {p: len(keys) for p, keys in labels.items()}
        arrows = {}
        for p, q in module.covers():
            lookup = {k: 1 << i for i, k in enumerate(labels.get(q, ()))}
            arrows[p, q] = tuple(lookup.get(k, 0) for k in labels.get(p, ()))
        return cls(module.axes, dims, arrows)

    def dim(self, p):
        return self.dims.get(p, 0)

    def matrix(self, p, q):
        if not le(p, q):
            raise ValueError("decreasing grade")
        if not self.dim(p):
            return ()
        if (p, q) not in self._matrices:
            cur, out = p, identity(self.dim(p))
            for i in range(self.d):
                while cur[i] < q[i]:
                    nxt = cur[:i] + (cur[i] + 1,) + cur[i + 1:]
                    out = mul(self.arrows[cur, nxt], out)
                    cur = nxt
            self._matrices[p, q] = out
        return self._matrices[p, q]

    def image(self, p, q):
        if (p, q) not in self._images:
            self._images[p, q] = Span(self.matrix(p, q)).basis
        return self._images[p, q]

    @staticmethod
    def rank(image):
        return len(image)

    def isomorphism(self, other, graph):
        return natural_iso(self, other, graph) is not None


def parity(mask):
    return mask.bit_count() & 1


class System:
    """Sparse elimination of affine equations over F_2."""

    def __init__(self, pivots=None):
        self.pivots = {} if pivots is None else pivots.copy()

    def add(self, equation):
        while equation > 1:
            i = equation.bit_length() - 1
            if i not in self.pivots:
                self.pivots[i] = equation
                return True
            equation ^= self.pivots[i]
        return not equation

    def solve(self, preferred=0):
        answer = preferred | 1
        for i, row in sorted(self.pivots.items()):
            if parity(answer & row):
                answer ^= 1 << i
        return answer

    def models(self, count):
        free = [i for i in range(1, count + 1) if i not in self.pivots]
        for assignment in range(1 << len(free)):
            yield self.solve(sum(1 << free[i] for i in bits(assignment)))


class Block:
    """A symbolic matrix of distinct variables in column order."""

    def __init__(self, start, n, m):
        self.start, self.n, self.m = start, n, m
        self.stop = start + n * m

    def entry(self, row, col):
        return 1 << (self.start + col * self.n + row)

    def read(self, solution):
        return tuple((solution >> (self.start + col * self.n)) & ((1 << self.n) - 1)
                     for col in range(self.m))


def _commutes(system, a, b, f, g):
    """Add b f = g a for two symbolic blocks f, g."""
    for j in range(f.m):
        for i in range(g.n):
            row = 0
            for k in bits(a[j]):
                row ^= g.entry(i, k)
            for k in range(f.n):
                if b[k] & (1 << i):
                    row ^= f.entry(k, j)
            if not system.add(row):
                return False
    return True


def _invertible(system, blocks, preferred):
    # If A kills v, every valid matrix must have a first nonzero row in Av.
    # Branch on that row. Each surviving branch excludes the current model.
    pending = [system]
    while pending:
        state = pending.pop()
        solution = state.solve(preferred)
        for block in blocks:
            kernel = Span(block.read(solution)).kernel
            if kernel:
                for i in range(block.n):
                    expr = sum(block.entry(i, j) for j in bits(kernel))
                    branch = System(state.pivots)
                    if branch.add(expr ^ 1):
                        pending.append(branch)
                    if not state.add(expr):
                        break
                break
        else:
            return [block.read(solution) for block in blocks]
    return None


def image_map(module, layer, source, target):
    a = module.matrix(source.right[layer], target.right[layer])
    span = Span(target.images[layer])
    return tuple(span.coordinates(apply(a, col)) for col in source.images[layer])


def natural_iso(m, n, graph):
    """Return simultaneous component isomorphisms, or None if impossible."""
    system, blocks, preferred, offset = System(), [], 0, 1
    for cell in graph.cells:
        r = len(cell.images[0])
        assert r == len(cell.images[1])
        block = Block(offset, r, r)
        blocks.append(block)
        offset = block.stop
        for i in range(r):
            preferred |= block.entry(i, i)
        if r == 1 and not system.add(block.entry(0, 0) ^ 1):
            return None
    for i, j in graph.arrows():
        source, target = graph.cells[i], graph.cells[j]
        a = image_map(m, 0, source, target)
        b = image_map(n, 1, source, target)
        if len(Span(a).basis) != len(Span(b).basis):
            return None
        if not _commutes(system, a, b, blocks[i], blocks[j]):
            return None
    return _invertible(system, blocks, preferred)


def shift(grade, t):
    return tuple(x + t for x in grade)


class Hom:
    """All natural maps from source to target shifted by delta."""

    def __init__(self, source, target, delta):
        self.source, self.target, self.delta = source, target, delta
        self.indices, self.blocks, self.system = {}, {}, System()
        offset = 1
        for p in source.indices():
            q = target.index(shift(source.grade(p), delta))
            self.indices[p] = q
            self.blocks[p] = Block(offset, target.dim(q), source.dim(p))
            offset = self.blocks[p].stop
        for p, r in source.covers():
            a = source.matrix(p, r)
            b = target.matrix(self.indices[p], self.indices[r])
            if not _commutes(self.system, a, b, self.blocks[p], self.blocks[r]):
                raise AssertionError("the zero map is always natural")
        self.count = offset - 1
        self.dimension = self.count - len(self.system.pivots)


def _returns(system, f, g, solution, fixed_first):
    """Impose g[delta] f = structure[2 delta], fixing one crossing."""
    m = f.source
    for p, fp in f.blocks.items():
        if not fp.m:
            continue
        r = m.index(shift(m.grade(p), 2 * f.delta))
        rhs = m.matrix(p, r)
        q = f.indices[p]
        if not fp.n:
            if any(rhs):
                return False
            continue
        gq = g.blocks[q]
        transport = m.matrix(g.indices[q], r)
        for j in range(fp.m):
            for i in range(m.dim(r)):
                row = (rhs[j] >> i) & 1
                for k in range(gq.n):
                    if transport[k] & (1 << i):
                        for h in range(fp.n):
                            a, b = fp.entry(h, j), gq.entry(k, h)
                            fixed, variable = (a, b) if fixed_first else (b, a)
                            if solution & fixed:
                                row ^= variable
                if not system.add(row):
                    return False
    return True


def interleaves(m, n, delta):
    """Independent F_2 decision, using no rank tests or equality graph."""
    delta = rational(delta)
    if delta < 0 or m.d != n.d:
        raise ValueError("invalid shift or dimension")
    f, g = Hom(m, n, delta), Hom(n, m, delta)
    if g.dimension < f.dimension:
        f, g = g, f
    for fixed in f.system.models(f.count):
        system = System(g.system.pivots)
        if (_returns(system, f, g, fixed, True) and
                _returns(system, g, f, fixed, False)):
            return True
    return False


def interleaving_distance(m, n):
    return least_true(breakpoints(m, n, (1, 2)), lambda t: interleaves(m, n, t))
