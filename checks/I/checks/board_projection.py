"""Finite checks for review/projection-adversary.md. Python 3.10+, standard library.

Run python board_projection.py --verify to compare against the archived certificate.
Run python board_projection.py --write to rebuild that certificate.
This is not a proof about all PL or continuous functions.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random

TARGET = Path(__file__).with_suffix(".json")
VX, VY, C, D, A_OUT, B_OUT, SX, SY = (
    (1, 0), (0, 1), (2, 1), (1, 2), (3, 0), (0, 3), (3, 2), (2, 3)
)
GEN = (VX, VY)
REL = (C, D, A_OUT, B_OUT)
SYZ = (SX, SY)
POINTS = [(x, y) for x in range(-1, 5) for y in range(-1, 5)]


def check(ok: bool, msg: str) -> None:
    if not ok:
        raise ArithmeticError(msg)


def le(x, y):
    return x[0] <= y[0] and x[1] <= y[1]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def zero(n):
    return [[0] * n for _ in range(n)]


def trans(a):
    return [list(x) for x in zip(*a)]


def neg(a, p):
    return [[-e % p for e in row] for row in a]


def mul(a, b, p):
    if not a or not b:
        return []
    bt = trans(b)
    return [[sum(x * y for x, y in zip(row, col)) % p for col in bt] for row in a]


def add(a, b, p):
    return [[(x + y) % p for x, y in zip(r, s)] for r, s in zip(a, b)]


def join(a, b):
    return [r + s for r, s in zip(a, b)]


def gauss(a, p):
    b = [row[:] for row in a]
    k = 0
    for j in range(len(b[0]) if b else 0):
        pivot = next((i for i in range(k, len(b)) if b[i][j] % p), None)
        if pivot is None:
            continue
        b[k], b[pivot] = b[pivot], b[k]
        scale = pow(b[k][j], -1, p)
        b[k] = [scale * x % p for x in b[k]]
        for i in range(len(b)):
            if i != k and b[i][j] % p:
                w = b[i][j]
                b[i] = [(x - w * y) % p for x, y in zip(b[i], b[k])]
        k += 1
        if k == len(b):
            break
    return k, b


def inv(a, p):
    n = len(a)
    _, aug = gauss(join(a, eye(n)), p)
    result = [row[n:] for row in aug]
    check(mul(a, result, p) == eye(n), "singular block")
    return result


def rank(a, p):
    return gauss(a, p)[0]


def sparse_rank(rows, keep_dest, keep_source, p):
    basis = {}
    for i, row in rows:
        if not i & keep_dest:
            continue
        v = {key: x for key, x in row.items() if key[0] & keep_source}
        while v:
            lead = min(v)
            if lead not in basis:
                scale = pow(v[lead], -1, p)
                basis[lead] = {k: x * scale % p for k, x in v.items()}
                break
            z = v[lead]
            for k, w in basis[lead].items():
                new = (v.get(k, 0) - z * w) % p
                if new:
                    v[k] = new
                elif k in v:
                    del v[k]
    return len(basis)


def blocks(a, row_ids, col_ids, r):
    return [[a[i * r + ri][j * r + cj] for j in col_ids for cj in range(r)]
            for i in row_ids for ri in range(r)]


def all_subsets(n):
    for size in range(n + 1):
        yield from combinations(range(n), size)


def marker(pt):
    return {(1, 0): "X", (2, 0): "X", (0, 1): "Y", (0, 2): "Y",
            (1, 1): "W", (2, 1): "C", (1, 2): "D"}.get(pt)


class Board:
    def __init__(self, a, p):
        self.m = a
        self.p = p
        r = self.r = len(a)
        i, z = eye(r), zero(r)
        self.lift = {"X": i + z, "Y": z + i, "W": eye(2 * r), "C": z + i, "D": z + i}
        self.proj = {"X": join(i, z), "Y": join(z, i), "W": eye(2 * r),
                     "C": join(neg(i, p), i), "D": join(neg(a, p), i)}
        self.mid = join(i, i) + join(i, a)
        self.d1 = join(self.mid, eye(2 * r))
        self.d2 = neg(inv(self.mid, p), p) + eye(2 * r)
        self.ranks = {}

    def dim(self, j):
        return 0 if j is None else len(self.proj[j])

    def arrow(self, x, y):
        return mul(self.proj[y], self.lift[x], self.p) if x and y else []

    def check_diagram(self):
        r, p = self.r, self.p
        check(mul(self.d1, self.d2, p) == zero(2 * r), "resolution d1 d2")
        for a, rows, cols in [(self.d1, 2, 4), (self.d2, 4, 2)]:
            for rr in all_subsets(rows):
                for cc in all_subsets(cols):
                    self.ranks[(rows, tuple(rr), tuple(cc))] = rank(blocks(a, rr, cc, r), p)
        for t in POINTS:
            g, h, s = [[i for i, a in enumerate(grades) if le(a, t)]
                       for grades in [GEN, REL, SYZ]]
            r1, r2 = self.ranks[(2, tuple(g), tuple(h))], self.ranks[(4, tuple(h), tuple(s))]
            check(r2 == len(s) * r, "syzygy injectivity")
            check(r1 + r2 == len(h) * r, "relation exactness")
            check(len(g) * r - r1 == self.dim(marker(t)), "wrong dimension")
            if marker(t) and h:
                check(not any(any(row) for row in mul(self.proj[marker(t)],
                    blocks(self.d1, range(2), h, r), p)), "active relation does not vanish")
            # Alternative birth schedule on the common space in Section 7.
            g0 = [0, 1] if le((1, 1), t) else []
            s0 = [i for i, z in enumerate([(3, 1), (1, 3)]) if le(z, t)]
            h0 = g0 + [i + 2 for i in s0]
            r10 = self.ranks[(2, tuple(g0), tuple(h0))]
            r20 = self.ranks[(4, tuple(h0), tuple(s0))]
            check(r10 == r * len(g0) and r20 == r * len(s0), "inactive schedule")
            check(r10 + r20 == r * len(h0), "inactive schedule not exact")
        for x in POINTS:
            for y in POINTS:
                if le(x, y) and marker(x) and marker(y):
                    arrow = self.arrow(marker(x), marker(y))
                    self.ranks[("arrow", x, y)] = rank(arrow, p)
                    for w in POINTS:
                        if le(x, w) and le(w, y):
                            check(marker(w) is not None, "support not convex")
                            check(mul(self.arrow(marker(w), marker(y)), self.arrow(marker(x), marker(w)), p)
                                  == arrow, "diagram composition")
        for v in GEN:
            for delta in [0, 1]:
                y = tuple(t + delta for t in v)
                check(self.ranks[("arrow", v, y)] == r, "birth map not injective")
        for x in POINTS:
            if marker(x):
                check(marker(tuple(a + 2 for a in x)) is None, "2L displacement")
        h1 = join(trans(inv(self.mid, p)), zero(2 * r))
        h2 = zero(2 * r) + eye(2 * r)
        d0, d1 = trans(self.d1), trans(self.d2)
        check(mul(h1, d0, p) == eye(2 * r), "homotopy bottom")
        check(add(mul(d0, h1, p), mul(h2, d1, p), p) == eye(4 * r), "homotopy middle")
        check(mul(d1, h2, p) == eye(2 * r), "homotopy top")
        for mat, rows, cols, radius in [
            (d0, REL, GEN, 0), (d1, SYZ, REL, 0),
            (h1, GEN, REL, 2), (h2, REL, SYZ, 2)]:
            for i, row in enumerate(mat):
                for j, value in enumerate(row):
                    if value:
                        x, y = rows[i // r], cols[j // r]
                        check(sum(max(0, b - a) for a, b in zip(x, y)) <= radius, "misplaced map")

    def intertwiner(self, test):
        d, r = len(test), self.r
        mat = [[(self.m[i][a] * (b == j) - (i == a) * test[b][j]) % self.p
                for a in range(r) for b in range(d)] for i in range(r) for j in range(d)]
        return r * d - rank(mat, self.p)
def oriented_cells(k, mode):
    """Triangle meshes with k subdivisions per unit. Triangles are counterclockwise."""
    faces, squares = [], []
    for i in range(3 * k):
        for j in range(3 * k):
            a, b, c, d = (i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1)
            if (mode == 0) or (mode == 2 and (i + j) % 2):
                pair = [(a, b, c), (a, c, d)]
            else:
                pair = [(a, b, d), (b, c, d)]
            squares.append(pair)
            faces.extend(pair)
    edges = sorted({tuple(sorted(e)) for t in faces for e in combinations(t, 2)})
    verts = sorted({(a,) for e in edges for a in e})
    cells = verts + edges + faces
    masks = {t: 1 << j for j, t in enumerate(cells)}

    def closure(t):
        return masks[t] | sum(masks[s] for l in range(1, len(t)) for s in combinations(sorted(t), l))

    closed = [closure(t) for t in faces]
    square_closures = [closure(a) | closure(b) for a, b in squares]
    return [verts, edges, faces], masks, closed, square_closures


def cochains(board, k, mesh):
    cells, index, _, _ = mesh
    p = board.p

    def cell_marker(t):
        return marker(tuple(sum(q[i] for q in t) // (len(t) * k) for i in [0, 1]))

    tag = {t: cell_marker(t) for t in index}
    dims = [[(index[t], board.dim(tag[t])) for t in level if tag[t]] for level in cells]
    rows = [{}, {}]
    for j in [0, 1]:
        for t in cells[j + 1]:
            if not tag[t]:
                continue
            for a in range(board.dim(tag[t])):
                rows[j][(index[t], a)] = {}
            for no in range(len(t)):
                raw = t[:no] + t[no + 1:]
                s = tuple(sorted(raw))
                if not tag[s]:
                    continue
                sign = (-1) ** (no + int(raw != s))
                # Stalk map goes from face s to coface t. Use original dual basis throughout.
                m = trans(board.arrow(tag[t], tag[s]))
                for a, row in enumerate(m):
                    for b, v in enumerate(row):
                        if v:
                            rows[j][(index[t], a)][(index[s], b)] = (sign * v) % p
    for tr in rows[1].values():
        coeff = Counter()
        for ij, z in tr.items():
            for jk, w in rows[0][ij].items():
                coeff[jk] += z * w
        check(all(x % p == 0 for x in coeff.values()), "cellular d1 d0")
    return dims, [[(key[0], row) for key, row in rd.items()] for rd in rows]


def cohom(mask, data, p):
    dims, rows = data
    c0, c1, c2 = [sum(d for bit, d in level if bit & mask) for level in dims]
    r0, r1 = [sparse_rank(level, mask, mask, p) for level in rows]
    values = (c0 - r0, c1 - r0 - r1, c2 - r1)
    check(min(values) >= 0, "negative Betti number")
    return values


def region_masks(mesh, k):
    _, index, faces, squares = mesh
    full = (1 << len(index)) - 1
    output = {0, full}
    if k == 1:
        for chosen in all_subsets(9):
            m = 0
            for i in chosen:
                m |= squares[i]
            output.update({m, full ^ m})
    # Difference of two closed subcomplexes. The choice is deterministic across versions.
    rng = Random(20261229)
    for _ in range(128):
        m = n = 0
        for face in faces:
            seed = rng.getrandbits(2)
            if seed <= 1:
                m |= face
            if seed == 2:
                n |= face
        output.add(m & ~n)
    return sorted(output)


def difference_check():
    passed = 0
    for size in range(1, 14, 2):
        bars = [(i, j) for i in range(size) for j in range(i, size)]
        for a, b in bars:
            def polynomial(u, v):
                lo, hi = max(u, a), min(v, b)
                if lo > hi:
                    return 0, 0
                return (int(lo % 2 == 0 and hi % 2 == 0), int(lo % 2 == 1 and hi % 2 == 1))

            for u, v in bars:
                if u == v:
                    coeff = [0, 0]
                    coeff[u % 2] = int(a <= u <= b)
                    check(polynomial(u, v) == tuple(coeff), "singleton")
                else:
                    values = zip(polynomial(u, v), polynomial(u + 1, v),
                                 polynomial(u, v - 1), polynomial(u + 1, v - 1))
                    delta = tuple(x - y - z + w for x, y, z, w in values)
                    s = (1 if (v - u) % 2 == 0 else -1) * int(a <= u and v <= b)
                    check(delta == (s, s), "endpoint inversion")
                passed += 1
    return passed


def shifted_tag(grade, off):
    return marker((grade[0] + off[0], grade[1] + off[1]))


def translated_hom(test, target, off, end):
    """Return Hom dimension and rank under a shift. Offsets are in floor-grid units.
    A common time inside each cell suffices for these step modules.
    """
    source = [shifted_tag(u, off) for u in GEN]
    if not any(source):
        return 0, 0
    p, d = target.p, test.r
    cols = [(i, a, b) for i, u in enumerate(source)
            for a in range(target.dim(u)) for b in range(d)]
    equations = []
    for j, e in enumerate(REL):
        dest = shifted_tag(e, off)
        if dest is None:
            continue
        coefficients = [blocks(test.d1, [i], [j], d) for i in range(2)]
        arrows = [target.arrow(u, dest) if u else None for u in source]
        for row in range(target.dim(dest)):
            for q in range(d):
                equations.append([
                    (arrows[i][row][a] * coefficients[i][b][q]) % p
                    if any(any(lin) for lin in coefficients[i]) else 0
                    for i, a, b in cols])
    transported = []
    for i, grade in enumerate(GEN):
        later = shifted_tag(grade, end)
        if not source[i] or not later:
            continue
        transmat = target.arrow(source[i], later)
        for row in range(target.dim(later)):
            for q in range(d):
                transported.append([transmat[row][a] if i == j and b == q else 0
                                    for j, a, b in cols])
    u = rank(equations, p)
    return len(cols) - u, rank(equations + transported, p) - u


def metric_check(left, right):
    """Fréchet coordinates on an odd cycle with edge length 4."""
    n, L = 5, 32
    K = 10 * L
    dist = [[4 * min(abs(x - y), n - abs(x - y)) for x in range(n)] for y in range(n)]
    check(3 * max(map(max, dist)) < L, "metric scale")
    assignments = []
    for x in range(n):
        obj = []
        for i in range(n):
            seq = sorted(dist[i])
            seq.remove(dist[i][x])
            for j, u in enumerate([dist[i][x]] + seq):
                obj.append((i * K + u, i * K, left if j == 0 else right))
        assignments.append(obj)
    cache = {}

    def inspect(obj, birth, death):
        total = [0, 0]
        for h, k, target in obj:
            off = ((birth - h) // L, (birth - k) // L)
            end = ((death - h) // L, (death - k) // L)
            key = (target, off, end)
            if key not in cache:
                cache[key] = translated_hom(left, target, off, end)
            for j, value in enumerate(cache[key]):
                total[j] += value
        return total

    windows = 0
    for x, obj in enumerate(assignments):
        for y, other in enumerate(assignments):
            check(max(abs(a - b) for (a, _, _), (b, _, _) in zip(obj, other)) == dist[x][y],
                  "sup pointwise translation")
            check(sorted((a, b) for a, b, _ in obj) == sorted((a, b) for a, b, _ in other),
                  "position multiset")
            for delta in range(dist[x][y]):
                s = x * K
                _, rank_x = inspect(obj, s, s + 2 * delta)
                dim_y, _ = inspect(other, s + delta, s + delta)
                check(rank_x == left.r and dim_y == 0, "Hom erosion lower certificate")
                windows += 1
    return windows


def tree_intertwiner(left, right, m):
    """Direct linear conditions on a center map preserving N_i and H_i in Section 10."""
    r, p = left.r, left.p
    n = m * r
    constraints = []
    for i in range(m):
        j = (i + 1) % m
        u, v = (left.m, right.m) if j == 0 else (eye(r), eye(r))
        for a in range(n):
            if a // r in (i, j):
                for b in range(n):
                    if b // r not in (i, j):
                        row = [0] * (n * n)
                        row[a * n + b] = 1
                        constraints.append(row)
        for b in range(r):
            z = [0] * n
            z[i * r + b] = 1
            for a in range(r):
                z[j * r + a] = u[a][b]
            for a in range(r):
                row = [0] * (n * n)
                for l in range(n):
                    row[(j * r + a) * n + l] = z[l]
                    for k in range(r):
                        row[(i * r + k) * n + l] = -v[a][k] * z[l] % p
                constraints.append(row)
    result = n * n - rank(constraints, p)
    check(result == right.intertwiner(left.m), "tree Hom dimension differs")
    return result


def main():
    pairs = [(2, [[0, 0, 1], [1, 0, 1], [0, 1, 0]]),
             (3, [[0, 1], [1, 2]]), (5, [[2]]), (7, [[2]]), (11, [[2]])]
    meshes = [(1, 0), (1, 1), (2, 2)]
    cases = []
    comparisons = 0
    comparisons_to_run = [(p, a, inv(a, p), "inverse") for p, a in pairs]
    comparisons_to_run += [(7, [[2]], [[3]], "different orders 3 and 6")]
    for p, a, b, case in comparisons_to_run:
        left, right = Board(a, p), Board(b, p)
        left.check_diagram()
        right.check_diagram()
        check(left.ranks == right.ranks, "submatrix or arrow ranks")
        h = [left.intertwiner(a), right.intertwiner(a)]
        check(h == [len(a), 0], "separating Hom probe")
        reports = []
        for k, mode in meshes:
            mesh = oriented_cells(k, mode)
            masks = region_masks(mesh, k)
            X, Y = [cochains(bd, k, mesh) for bd in [left, right]]
            digest = hashlib.sha256()
            largest = [0, 0, 0]
            for mask in masks:
                m, n = cohom(mask, X, p), cohom(mask, Y, p)
                check(m == n, f"cohomology mismatch {mask}")
                largest = [max(x, y) for x, y in zip(largest, m)]
                comparisons += 1
                digest.update(f"{mask:x}:{m[0]},{m[1]},{m[2]}\n".encode('ascii'))
            check(cohom(masks[-1], X, p) == (0, 0, 0), "full support should be acyclic")
            reports.append(dict(subdivision=k, diagonal_pattern=mode, distinct_regions=len(masks),
                                largest_betti_by_degree=largest, digest=digest.hexdigest()))
        cases.append(dict(prime=p, matrix=a, compared_matrix=b, case=case, checks=reports,
                          rank_comparisons=len(left.ranks), dimensions_Hom_from_A=h,
                          tested_metric_windows=metric_check(left, right),
                          tree_Hom_dim_3_and_4=[[tree_intertwiner(left, target, m)
                                                 for target in (left, right)] for m in (3, 4)],
                          probe_bars_0_to_2=h, probe_bars_1_to_2=[2 * len(a) ** 2 - v for v in h]))
    return dict(status="PASS", evidence="finite exact arithmetic only", scale_L=1,
                interval_inversion_checks=difference_check(), compared_regions=comparisons, cases=cases)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    command = parser.add_mutually_exclusive_group()
    command.add_argument("--verify", action="store_true")
    command.add_argument("--write", action="store_true")
    opts = parser.parse_args()
    result = main()
    if opts.verify:
        check(json.loads(TARGET.read_text(encoding="utf8")) == result, "archive differs")
    elif opts.write:
        TARGET.write_text(json.dumps(result, indent=2) + "\n", encoding="utf8")
    else:
        print(json.dumps(result, indent=2))
    print("PASS", result["compared_regions"], "regional comparisons,",
          result["interval_inversion_checks"], "interval checks")
