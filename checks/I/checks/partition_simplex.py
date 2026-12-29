"""Verify two opposite failures of barcode reconstruction over F_2.

Usage: python partition_simplex.py [--verify | --write]

The main example compares a common prefix P and the one-step extensions X
and Y. We also compare their extensions by a second step, sharing a single
terminal simplicial complex Z. All previous stages are literally equal.
An isomorphism at X and Y commuting with restrictions to P therefore extends
by the identity at every prior stage. It lifts to Z when both restrictions
from Z are onto. We compare actual image subspaces in P, not just dimensions.

Python 3.10+, standard library only. All cochain operations are exact.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from pathlib import Path
from typing import Iterable

Face = tuple[int, ...]
Complex = set[Face]
Partition = tuple[int, ...]


def require(truth: bool, message: str) -> None:
    if not truth:
        raise ValueError(message)


def sphere_product(a: int, b: int) -> Complex:
    """Staircase facets of boundary(Delta^(a+1)) x boundary(Delta^(b+1))."""
    facets = set()
    for u in combinations(range(a + 2), a + 1):
        for v in combinations(range(b + 2), b + 1):
            for horizontal in combinations(range(a + b), a):
                i = j = 0
                path = [u[i] * (b + 2) + v[j]]
                for step in range(a + b):
                    if step in horizontal:
                        i += 1
                    else:
                        j += 1
                    path.append(u[i] * (b + 2) + v[j])
                facets.add(tuple(path))
    return facets


def closure(facets: Complex) -> Complex:
    return {
        s for f in facets for size in range(1, len(f) + 1)
        for s in combinations(f, size)
    }


def relabel(faces: Complex, labels: dict[int, int]) -> Complex:
    return {tuple(sorted(labels[v] for v in f)) for f in faces}


def labels_for_gluing(a: Complex, b: Complex, shared: int) -> dict[int, int]:
    # The chosen facets coincide if shared=5. For a wedge they share vertex 0.
    la, lb = min(a), min(b)
    labels = dict(zip(lb[:shared], la[:shared]))
    free = sorted(set().union(*b) - set(labels))
    offset = max(set().union(*a)) + 1
    labels.update({v: offset + i for i, v in enumerate(free)})
    return labels


def pair(which: str) -> tuple[Complex, Face, Face]:
    a, b = sphere_product(1, 3), sphere_product(2, 2)
    sigma_a, sigma_b = min(a), min(b)
    shared = 5 if which == "separate_partitions_equal" else 1
    labels = labels_for_gluing(a, b, shared)
    b = relabel(b, labels)
    sigma_b = tuple(sorted(labels[v] for v in sigma_b))
    ka, kb = closure(a), closure(b)
    require(ka & kb == closure({sigma_a[:shared]}), "incorrect gluing")
    if shared == 5:
        require(sigma_a == sigma_b, "facets should coincide")
        m = (ka | kb) - {sigma_a}
        # Wedge an independently punctured S^4 at one vertex.
        offset = max(set().union(*m)) + 1
        vertices = (sigma_a[0], *range(offset, offset + 5))
        four_sphere = closure(set(combinations(vertices, 5)))
        tau = vertices[1:]
        return m | (four_sphere - {tau}), tau, sigma_a
    return (ka | kb) - {sigma_a, sigma_b}, sigma_a, sigma_b


def ordered_prefix(faces: Complex, final: Face) -> list[Face]:
    require(final not in faces and len(final) == 5, "final simplex")
    order = sorted(faces, key=lambda s: (len(s), s))
    seen = set()
    for f in order + [final]:
        require(len(f) == 1 or all(t in seen for t in combinations(f, len(f)-1)),
                "improper simplex-wise order")
        seen.add(f)
    return order


def bits(x: int):
    while x:
        v = x & -x
        yield v.bit_length() - 1
        x ^= v


def apply(cols: Iterable[int], x: int) -> int:
    cols = tuple(cols)
    value = 0
    for j in bits(x):
        value ^= cols[j]
    return value


class Echelon:
    """Binary column reduction with optional tracked linear combinations."""

    def __init__(self) -> None:
        self.pivots: dict[int, tuple[int, int]] = {}

    def reduce(self, x: int, label: int = 0) -> tuple[int, int]:
        while x:
            leading = x.bit_length() - 1
            if leading not in self.pivots:
                break
            y, stored = self.pivots[leading]
            x ^= y
            label ^= stored
        return x, label

    def insert(self, x: int, label: int = 0) -> tuple[int, int]:
        x, label = self.reduce(x, label)
        if x:
            self.pivots[x.bit_length()-1] = (x, label)
        return x, label


def span(vectors: Iterable[int]) -> tuple[int, ...]:
    """All vectors in a *cohomology* subspace, tiny in these examples."""
    basis = {0}
    for v in vectors:
        basis |= {x ^ v for x in basis}
    return tuple(sorted(basis))


def dim(space: tuple[int, ...]) -> int:
    n = len(space)
    require(n > 0 and not (n & (n-1)), "not a finite F2 subspace")
    return n.bit_length() - 1


def partitions(n: int, minimum: int = 1):
    if n == 0:
        yield ()
    for a in range(minimum, n+1):
        for rest in partitions(n-a, a):
            yield (a, *rest)


PARTS = tuple(p for n in range(1, 5) for p in partitions(n))


class Cohomology:
    def __init__(self, faces: Complex):
        self.cells = [sorted(f for f in faces if len(f) == d+1) for d in range(5)]
        self.index = [{s: i for i, s in enumerate(group)} for group in self.cells]
        self.count = [len(g) for g in self.cells]
        self.delta = [[0] * n for n in self.count]
        for d in range(4):
            for row, s in enumerate(self.cells[d+1]):
                for t in combinations(s, d+1):
                    self.delta[d][self.index[d][t]] |= 1 << row
        self.reps: list[list[int]] = []
        self.decoder: list[Echelon] = []
        for d in range(5):
            # First insert every coboundary with zero cohomology label.
            decoder = Echelon()
            if d:
                for j, boundary in enumerate(self.delta[d-1]):
                    require(apply(self.delta[d], boundary) == 0, f"delta^2, {d}, {j}")
                    decoder.insert(boundary)
            boundary_rank = len(decoder.pivots)
            reps = []
            differential = Echelon()
            for j, column in enumerate(self.delta[d]):
                remainder, relation = differential.insert(column, 1 << j)
                if remainder:
                    continue
                # A dependence in delta gives a cocycle in its source.
                require(apply(self.delta[d], relation) == 0, "invalid kernel vector")
                if decoder.insert(relation, 1 << len(reps))[0]:
                    reps.append(relation)
            require(len(reps) + boundary_rank + len(differential.pivots)
                    == self.count[d], "rank-nullity equation")
            self.reps.append(reps)
            self.decoder.append(decoder)
            for j, rep in enumerate(reps):
                require(self.decode(d, rep) == 1 << j, "cohomology coordinates")
        self.betti = [len(g) for g in self.reps]
        self.part = {p: self.product_space(p) for p in PARTS}
        for p in PARTS:
            for ordering in set(permutations(p)):
                require(self.product_space(ordering) == self.part[p],
                        f"permutation of cup factors {p}")
        self.cup = {(q, k): span(v for p, values in self.part.items()
                                if (sum(p), len(p)) == (q, k) for v in values)
                    for q in range(1, 5) for k in range(1, q+1)}

    def decode(self, d: int, cochain: int) -> int:
        leftover, label = self.decoder[d].reduce(cochain)
        require(leftover == 0, f"degree-{d} cochain not closed")
        return label

    def aw(self, degrees: Partition, reps: tuple[int, ...]) -> int:
        """Iterated Alexander-Whitney formula, with overlaps of one vertex."""
        result = 0
        for i, simplex in enumerate(self.cells[sum(degrees)]):
            start = 0
            for degree, rep in zip(degrees, reps):
                piece = simplex[start:start+degree+1]
                if not (rep >> self.index[degree][piece]) & 1:
                    break
                start += degree
            else:
                result |= 1 << i
        return result

    def product_space(self, p: Partition) -> tuple[int, ...]:
        return span(self.decode(sum(p), self.aw(p, basis_tuple))
                    for basis_tuple in product(*(self.reps[d] for d in p)))

    def total_positive_bias(self) -> Fraction:
        """Enumerate B(x,y)=0 on the full direct sum of positive degrees."""
        inputs = [(d, r) for d in range(1, 5) for r in self.reps[d]]
        table = []
        for i, a in inputs:
            row = []
            for j, b in inputs:
                value = 0
                if i+j <= 4:
                    value = self.decode(i+j, self.aw((i, j), (a, b)))
                    value <<= sum(self.betti[1:i+j])
                row.append(value)
            table.append(row)
        count = 0
        size = 1 << len(inputs)
        for y in range(size):
            cols = [apply(row, y) for row in table]
            count += sum(apply(cols, x) == 0 for x in range(size))
        return Fraction(count, size*size)

    def restrict_to(self, prefix: Cohomology) -> list[list[int]]:
        columns = []
        for d in range(5):
            indices = [self.index[d][face] for face in prefix.cells[d]]
            def restrict_cochain(c: int) -> int:
                return sum(((c >> index) & 1) << j for j, index in enumerate(indices))
            if d:
                for c in self.delta[d-1]:
                    require(prefix.decode(d, restrict_cochain(c)) == 0,
                            "restriction of coboundary")
            columns.append([prefix.decode(d, restrict_cochain(c)) for c in self.reps[d]])
        return columns

    def summary(self) -> dict:
        return {
            "f_vector": self.count,
            "betti_0_to_4": self.betti,
            "partition_dimensions": {"+".join(map(str, p)): dim(w)
                                     for p, w in self.part.items() if len(p) >= 2},
            "H4_partitions": {"+".join(map(str, p)): self.part[p]
                              for p in [(1, 3), (2, 2)]},
            "H4_two_cup_dimension": dim(self.cup[4, 2]),
        }


def verify(which: str, reverse_vertices: bool = False) -> dict:
    p, sx, sy = pair(which)
    if reverse_vertices:
        labels = {i: -i for i in set().union(*p)}
        p = relabel(p, labels)
        sx, sy = (next(iter(relabel({s}, labels))) for s in (sx, sy))
    order = ordered_prefix(p, sx)
    require(ordered_prefix(p, sy) == order, "identical prefix")
    prefix = Cohomology(p)
    x, y = Cohomology(p | {sx}), Cohomology(p | {sy})
    rx, ry = x.restrict_to(prefix), y.restrict_to(prefix)
    z = Cohomology(p | {sx, sy})
    z_to_x, z_to_y, z_to_p = z.restrict_to(x), z.restrict_to(y), z.restrict_to(prefix)
    for end, f, g in [(x, z_to_x, rx), (y, z_to_y, ry)]:
        for d in range(5):
            require(dim(span(f[d])) == end.betti[d], "terminal surjection")
            require([apply(g[d], c) for c in f[d]] == z_to_p[d], "terminal composition")
        for t in PARTS:
            image = span(apply(f[sum(t)], c) for c in z.part[t])
            require(image == end.part[t], "partition surjection from same terminal")
        for (q, k), w in z.cup.items():
            image = span(apply(f[q], c) for c in w)
            require(image == end.cup[q, k], "cup surjection from same terminal")
    require(dim(z.cup[4, 2]) == 2 and dim(z.part[1, 3]) == dim(z.part[2, 2]) == 1,
            "terminal products")
    require(all(dim(w) == 0 for (q, k), w in z.cup.items()
                if k >= 2 and (q, k) != (4, 2)), "terminal cup depths")
    expected = 3 if which == "separate_partitions_equal" else 2
    require(z.betti == [1, 1, 2, 1, expected], "terminal ordinary dimensions")
    require(x.betti == y.betti and x.count == y.count, "endpoints differ in size")
    for degree in range(5):
        require(span(rx[degree]) == span(ry[degree]) and
                dim(span(rx[degree])) == prefix.betti[degree], "ordinary restrictions")
    for ptn in PARTS:
        r = sum(ptn)
        for end, restriction in [(x, rx), (y, ry)]:
            require(set(apply(restriction[r], v) for v in end.part[ptn]) <=
                    set(prefix.part[ptn]), "partition restriction")
    def signature(obj: Cohomology, maps: list[list[int]], space: str):
        if space == "partition":
            return {t: (dim(w), span(apply(maps[sum(t)], v) for v in w))
                    for t, w in obj.part.items()}
        return {t: (dim(w), span(apply(maps[t[0]], v) for v in w))
                for t, w in obj.cup.items()}
    part_equal = signature(x, rx, "partition") == signature(y, ry, "partition")
    cup_equal = signature(x, rx, "cup") == signature(y, ry, "cup")
    require(part_equal != cup_equal, "expected exactly one equality")
    bias_x, bias_y = x.total_positive_bias(), y.total_positive_bias()
    if which == "separate_partitions_equal":
        require((bias_x, bias_y) == (Fraction(17, 32), Fraction(25, 64)),
                "full positive-degree bias must see the overlap")
        require(part_equal, "all separate partitions must match")
        require(prefix.betti == [1, 1, 2, 1, 1] and x.betti == [1, 1, 2, 1, 2],
                "connected-sum Betti numbers")
        require([dim(obj.cup[4, 2]) for obj in (prefix, x, y)] == [1, 1, 2],
                "degree-four cup dimensions")
        for obj, r in [(x, rx), (y, ry)]:
            for t in [(1, 3), (2, 2)]:
                require(dim(obj.part[t]) == 1 and dim(prefix.part[t]) == 1 and
                        span(apply(r[4], v) for v in obj.part[t]) == prefix.part[t],
                        "partition isomorphism to common H4")
    else:
        require(bias_x == bias_y == Fraction(5, 8), "reverse full bias")
        require(cup_equal, "all cup modules must match")
        require(prefix.betti == [1, 1, 2, 1, 0] and x.betti == [1, 1, 2, 1, 1],
                "punctured-wedge Betti numbers")
        require([dim(obj.cup[4, 2]) for obj in (prefix, x, y)] == [0, 1, 1],
                "degree-four cup dimensions")
        require([dim(obj.part[t]) for obj in (x, y) for t in [(1, 3), (2, 2)]]
                == [1, 0, 0, 1], "opposite partitions")
        # These facts make the same endpoint isomorphism work at all depths.
        require(all(dim(obj.cup[q, k]) == 0 for obj in (x, y)
                    for (q, k) in obj.cup if k >= 2 and (q, k) != (4, 2)),
                "remaining cup flag must vanish")
    digest = sha256(json.dumps(order, separators=(",", ":")).encode()).hexdigest()
    return {
        "common_prefix_length": len(order),
        "prefix_order_sha256": digest,
        "final_simplices": {"X": sx, "Y": sy},
        "ordinary_equal": True, "separate_partitions_equal": part_equal,
        "separate_cup_modules_equal": cup_equal,
        "full_positive_binary_bias": {"X": str(bias_x), "Y": str(bias_y)},
        "prefix": prefix.summary(), "X": x.summary(), "Y": y.summary(),
        "common_terminal_Z": z.summary(),
        "terminal_restrictions_onto_each_module": True,
        "restriction_matrices_as_column_bitmasks": {
            "X": rx, "Y": ry, "Z_to_X": z_to_x, "Z_to_Y": z_to_y, "Z_to_prefix": z_to_p
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write", action="store_true", help="write adjacent JSON")
    group.add_argument("--verify", action="store_true", help="compare saved data")
    args = parser.parse_args()
    result = {
        "coefficient_field": "F2",
        "convention": "Only positive-degree factors. Integer v encodes the subset of basis "
                      "vectors in positions of the 1 bits of v, with least significant bit first.",
        "method": "Common simplex-wise prefixes, one-step and common-terminal extensions, "
                  "simplicial cohomology and iterated Alexander-Whitney products.",
    }
    for label in ("separate_partitions_equal", "cup_flags_equal"):
        result[label] = verify(label)
        reverse = verify(label, reverse_vertices=True)
        for obj in ("prefix", "X", "Y", "common_terminal_Z"):
            for prop in ("f_vector", "betti_0_to_4", "partition_dimensions",
                         "H4_two_cup_dimension"):
                require(result[label][obj][prop] == reverse[obj][prop], "vertex order")
    result["reverse_vertex_order_check"] = "PASS"
    result["result"] = "PASS"
    data = json.dumps(result, indent=2, sort_keys=True) + "\n"
    cert = Path(__file__).with_suffix(".json")
    if args.write:
        cert.write_text(data, encoding="utf-8", newline="\n")
    if args.verify:
        require(cert.read_text(encoding="utf-8") == data, "stored result mismatch")
        print("PASS", cert.name)
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
