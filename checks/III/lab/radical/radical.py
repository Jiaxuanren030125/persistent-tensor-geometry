"""Pairwise radical test over F2 and F4. All rows are exact packed field vectors."""

from dataclasses import dataclass
from functools import cache
from itertools import product


# Two bits per coefficient. In F4, 2 = a, 3 = a+1, a*a = a+1.
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))


def at(v, i):
    return (v >> (2 * i)) & 3


def unit(i, a=1):
    return a << (2 * i)


def pack(entries):
    return sum(unit(i, a) for i, a in enumerate(entries))


def terms(v):
    while v:
        i = (v.bit_length() - 1) // 2
        a = at(v, i)
        yield i, a
        v ^= unit(i, a)


@cache
def even_mask(bits):
    return ((1 << bits) - 1) // 3


def scale(v, a):
    if a < 2 or not v:
        return v if a else 0
    mask = even_mask(1 << v.bit_length().bit_length())
    high = (v >> 1) & mask
    av = high ^ ((high ^ (v & mask)) << 1)
    return av if a == 2 else av ^ v


def dot(x, y):
    z = 0
    for i, a in terms(x):
        z ^= MUL[a][at(y, i)]
    return z


def pivots(rows):
    """Largest column first, so existential variables can be eliminated first."""
    p = {}
    for r in rows:
        while r:
            j = (r.bit_length() - 1) // 2
            a = at(r, j)
            if j not in p:
                p[j] = scale(r, MUL[a][a])  # inverse in F2 or F4
                break
            r ^= scale(p[j], a)
    return p


def rank(rows):
    return len(pivots(rows))


def reduce_mod(v, p):
    for i in sorted(p, reverse=True):
        v ^= scale(p[i], at(v, i))
    return v


def low_span(rows, n):
    """Intersect a span with the first n coordinates."""
    return tuple(r for i, r in pivots(rows).items() if i < n)


def kernel(rows, n):
    cols = [unit(j) for j in range(n)]
    for i, r in enumerate(rows):
        for j, a in terms(r):
            cols[j] |= unit(n + i, a)
    return low_span(cols, n)


def project(rows, n):
    """Project a homogeneous solution space onto its first n variables."""
    return kernel(low_span(rows, n), n)


@dataclass(frozen=True)
class Rep:
    dims: tuple
    arrows: tuple  # (source, target, rows), rows are strings of field digits


@dataclass(frozen=True)
class Ambient:
    q: int
    L: tuple
    table: tuple  # multiplication on W, each entry a packed output vector
    corners: tuple  # UU, VV, UV, VU coordinate masks

    @property
    def w(self):
        return len(self.table)

    def mul(self, x, y):
        z = 0
        for i, a in terms(x):
            for j, b in terms(y):
                z ^= scale(self.table[i][j], MUL[a][b])
        return z

    def frobenius(self, x):
        y = self.mul(x, x)
        return y if self.q == 2 else self.mul(y, y)

    def binary(self):
        """Restrict the entire F4-algebra to F2, including ambient multiplication."""
        if self.q == 2:
            return self
        axis = range(2 * self.w)
        L = tuple(pack((MUL[at(r, j // 2)][1 << (j % 2)] >> b) & 1 for j in axis)
                  for r in self.L for b in (0, 1))
        def entry(i, j):
            a = MUL[1 << (i % 2)][1 << (j % 2)]
            v = scale(self.table[i // 2][j // 2], a)
            return pack((v >> k) & 1 for k in axis)
        table = tuple(tuple(entry(i, j) for j in axis) for i in axis)
        corners = tuple(pack(3 * ((m >> j) & 1) for j in axis) for m in self.corners)
        return Ambient(2, L, table, corners)


def ambient(U, V, q=2):
    if q not in (2, 4) or len(U.dims) != len(V.dims) or len(U.arrows) != len(V.arrows):
        raise ValueError("Expected two representations of the same quiver over F2 or F4")
    for R in (U, V):
        if any(n < 0 for n in R.dims):
            raise ValueError("Negative dimension")
        for s, t, f in R.arrows:
            if not (0 <= s < len(R.dims) and 0 <= t < len(R.dims)
                    and len(f) == R.dims[t] and all(len(row) == R.dims[s]
                    and all(0 <= int(a) < q for a in row) for row in f)):
                raise ValueError("Invalid arrow matrix")
    dims = [a + b for a, b in zip(U.dims, V.dims)]
    coords = [(v, i, j) for v, n in enumerate(dims) for i in range(n) for j in range(n)]
    idx = {e: k for k, e in enumerate(coords)}
    table = tuple(tuple(unit(idx[v, i, l]) if v == u and j == k else 0
                        for u, k, l in coords) for v, i, j in coords)
    masks = tuple(pack(3 * ((i >= U.dims[v], j >= U.dims[v]) == (a, b))
                       for v, i, j in coords) for a, b in ((0, 0), (1, 1), (0, 1), (1, 0)))
    L = []
    for (s, t, f), (s1, t1, g) in zip(U.arrows, V.arrows):
        if (s, t) != (s1, t1):
            raise ValueError("Different arrows or order")
        F = [tuple(map(int, row)) + (0,) * V.dims[s] for row in f]
        F += [(0,) * U.dims[s] + tuple(map(int, row)) for row in g]
        for i in range(dims[t]):
            for j in range(dims[s]):
                left = sum(unit(idx[t, i, k], F[k][j]) for k in range(dims[t]))
                right = sum(unit(idx[s, k, j], F[i][k]) for k in range(dims[s]))
                L.append(left ^ right)
    return Ambient(q, tuple(L), table, masks)


def compressed(A):
    """Fast reference route. Choose a kernel basis and evaluate actual powers."""
    w = A.w
    E = kernel(A.L, w)
    C = tuple(pivots(A.mul(x, y) ^ A.mul(y, x)
                     for i, x in enumerate(E) for y in E[:i]).values())
    H = pivots(C + tuple(A.frobenius(x) ^ x for x in E))
    def test(x):
        return sum(reduce_mod(A.mul(x, y), H) << (2 * w * (i + 1))
                   for i, y in enumerate(E))
    J = low_span((x | test(x) for x in E), w)
    return E, C, tuple(H.values()), J


def corner_dims(A, E, J):
    return tuple(rank(x & m for x in E) - rank(x & m for x in J) for m in A.corners)


def delta(corners):
    uu, vv, uv, _ = corners
    return uu + vv - 2 * uv


def lift(A, compact=False):
    """D(v, x, t, c) = 0, or D(v, t) = 0 after eliminating x and c by orbit sums."""
    w, q = A.w, A.q
    if not w:
        return [], 0
    t = w if compact else 2 * w
    c = t + w**q
    rows = [] if compact else [r << (2 * w) for r in A.L]  # Lx = 0
    # For q=2 the compact constraints make t symmetric, so one slot suffices.
    for s in range(1 if compact and q == 2 else q):
        stride = w**s
        for a in range(0, w**q, w * stride):
            for b in range(stride):
                for r in A.L:
                    rows.append(sum(unit(t + a + b + i * stride, z) for i, z in terms(r)))
    out = [unit(i) if compact else unit(i) ^ unit(w + i) for i in range(w)]
    def rotate(k):
        return (k % w) * w**(q - 1) + k // w
    for k, word in enumerate(product(range(w), repeat=q)):
        rot = rotate(k)
        if compact:
            if rot == k:
                out[word[0]] ^= unit(t + k)  # x_i = t_{i,...,i}
            else:
                orbit = {k}
                while rot != k:
                    orbit.add(rot)
                    rot = rotate(rot)
                # Repeat the row for every word, but count each orbit entry only once.
                rows.append(sum(unit(t + i) for i in orbit))
        else:
            r = unit(t + k) ^ unit(c + k) ^ unit(c + rot)
            if rot == k:
                r ^= unit(w + word[0])
            rows.append(r)
        z = unit(word[0])
        for j in word[1:]:
            z = A.mul(z, unit(j))
        for i, a in terms(z):
            out[i] ^= unit(t + k, a)
    return rows + out, c if compact else c + w**q


def expanded(A, compact=False):
    """Construct the full linear systems using only L and ambient structure constants."""
    w, m = A.w, len(A.L)
    D, n = lift(A, compact)
    z = n - w
    mask = unit(w) - 1
    K = list(A.L)  # Lx = 0
    for j in range(w):  # D(x e_j, R e_j) = B L e_j
        Lcol = pack(at(r, j) for r in A.L)
        for i, r in enumerate(D):
            v = r & mask
            xrow = pack(dot(v, row[j]) for row in A.table) if v else 0
            Rrow = (r >> (2 * w)) << (2 * (w + j * z))
            Brow = Lcol << (2 * (w + w * z + i * m))
            K.append(xrow | Rrow | Brow)
    aux = rank(r & ~mask for r in K)
    full = tuple(rank(r & (~mask | c) for r in K) for c in A.corners)
    nat = tuple(rank(r & c for r in A.L) for c in A.corners)
    dims = tuple(f - aux - l for f, l in zip(full, nat))
    return dict(D=(len(D), n), K=(len(K), w + w * z + len(D) * m),
                aux=aux, full=full, nat=nat, dims=dims, graph=None if compact else project(D, 2 * w),
                H=project(D, w), J=project(K, w))
