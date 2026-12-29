"""Independent finite audit of the orbit rotation and rank-drop argument.

Generic ranks come from polynomial elimination, never from taking the largest
rank observed on the finite family. Each specialization is compared with the
rank of the original, unsplit block matrix in model coordinates.
"""

from dataclasses import dataclass
from itertools import combinations_with_replacement, permutations, product

from finite import divrem, evaluate, extension, field, irreducibles, minus, plus, roots, times
from probes import TOP, Builder, RankOracle, arms, companion, offsets


def check(test, description):
    if not test:
        raise AssertionError(description)


def rotation(rep, n):
    """rep is a sorted list of residues, retaining multiplicities."""
    x = tuple(rep)
    gaps = [(b-a, b % n) for a, b in zip(x, x[1:] + (x[0]+n,))]
    _, after = max(gaps)
    return (-after) % n


def generic_minor(F, rows):
    """Fraction-free Bareiss elimination in F[y] with row and column pivots.

    At rank r the last nonzero pivot is an r-minor up to a unit. Return the
    empty minor 1 at rank zero. All divisions are checked for exactness.
    """
    a = [list(row) for row in rows]
    m, n = len(a), len(a[0]) if a else 0
    previous = (1,)
    for k in range(min(m, n)):
        pivot = next(((i, j) for i in range(k, m) for j in range(k, n)
                      if a[i][j]), None)
        if pivot is None:
            return k, previous
        i, j = pivot
        a[k], a[i] = a[i], a[k]
        if j != k:
            for row in a:
                row[k], row[j] = row[j], row[k]
        p = a[k][k]
        for i in range(k+1, m):
            for j in range(k+1, n):
                v = minus(F, times(F, p, a[i][j]), times(F, a[i][k], a[k][j]))
                if v and previous != (1,):
                    v, rem = divrem(F, v, previous)
                    check(not rem, "Nonexact polynomial division.")
                a[i][j] = v
        previous = p
    return min(m, n), previous


def specialized_rank(E, rows, y):
    """Dense row elimination, separate from the sparse direct rank oracle."""
    a = [[evaluate(E, p, y) for p in row] for row in rows]
    r = 0
    for j in range(len(a[0]) if a else 0):
        pivot = next((i for i in range(r, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[pivot], a[r] = a[r], a[pivot]
        inv = E.inv[a[r][j]]
        for i in range(r+1, len(a)):
            if a[i][j]:
                scale = E.mul[E.neg[E.mul[a[i][j]][inv]]]
                for b in range(j, len(a[i])):
                    a[i][b] = E.add[a[i][b]][scale[a[r][b]]]
        r += 1
    return r


def orbit_matrix(P, q, n, orbit, shift):
    """Symbolic line configurations with one variable y per orbit.

    Each nonzero coordinate in one slot is a monomial of coefficient one.
    The probe coefficients are left unchanged during the rotation.
    """
    def size(tup):
        return 2**tup.count(TOP)

    src, dst = offsets(map(size, P.inputs)), offsets(map(size, P.outputs))
    rows = [[()] * (len(orbit)*src[-1]) for _ in range(len(orbit)*dst[-1])]
    position = {t: i for i, t in enumerate(orbit)}
    for h, exps in enumerate(orbit):
        degrees = [q**((e+shift) % n) for e in exps]
        for r, c, coeff, perm in P.terms:
            a, b = P.inputs[c], P.outputs[r]
            image = tuple(exps[j] for j in perm)
            out_offset = position[image]*dst[-1] + dst[r]
            inp_offset = h*src[-1] + src[c]
            for col, basis in enumerate(product(*(range(2 if s == TOP else 1) for s in a))):
                choices = []
                for i, j in enumerate(perm):
                    arm = a[j]
                    if arm == b[i]:
                        choices.append(((basis[j], 0),))
                    elif arm in (0, 1):
                        choices.append(((arm, 0),))
                    else:
                        choices.append(((0, 0), (1, degrees[j] if arm == 3 else 0)))
                for coords in product(*choices):
                    row, power = 0, 0
                    for label, (bit, d) in zip(b, coords):
                        row = row * (2 if label == TOP else 1) + bit
                        power += d
                    i, j = out_offset + row, inp_offset + col
                    monomial = (0,)*power + (coeff,) if coeff else ()
                    rows[i][j] = plus(P.field, rows[i][j], monomial)
    return rows


@dataclass
class Audit:
    order: int
    cost: int
    reference: int
    answers: dict
    exception_count: int
    orbit_count: int
    degree_sum: int
    root_count: int
    root_bound: int
    ground_minor_degree: int | None


def audit(F, n, P):
    """Audit every f and all n of its roots. P.field must be F or E=F_(q^n)."""
    q, k = F.order, P.order
    E = extension(F, n)
    if n < 2 or P.field not in (F, E):
        raise ValueError("Use n >= 2 and coefficients in the ground or splitting field.")
    members = tuple(irreducibles(F, n))
    by_root = {x: f for f in members for x in roots(E, f)}
    check(len(by_root) == n*len(members), "Incorrect degree-n root enumeration.")
    check(len(by_root) >= q**n - sum(q**i for i in range(1, n//2+1)),
          "Degree-n element lower bound failed.")
    src, dst = P.dimensions((n,)*4 + (2*n,))
    cost = src + dst
    ceiling = (n+k-1)//k
    entry_bound = k * q**(n-ceiling)
    direct = {}
    for f in members:
        matrix = RankOracle(P.field, arms(companion(F, f))).expand(P)
        check((matrix.ncols, matrix.nrows) == (src, dst), "Physical dimensions differ.")
        direct[f] = matrix.rank(P.field)

    split = dict.fromkeys(by_root, 0)
    witness_zeros = set()
    generic = degree_sum = num_orbits = split_src = split_dst = tuple_count = 0
    common_pencil = ground_degree = None
    for rep in combinations_with_replacement(range(n), k):
        orbit = tuple(sorted(set(permutations(rep))))
        shift = rotation(rep, n)
        check(all((e+shift) % n <= n-ceiling for e in rep), "Rotation failed.")
        rows = orbit_matrix(P, q, n, orbit, shift)
        check(all(len(p)-1 <= entry_bound for row in rows for p in row),
              "Entry degree exceeded its bound.")
        if k == 1 and P.field is F:
            if common_pencil is not None:
                check(rows == common_pencil, "Ground pencils are not identical.")
            common_pencil = rows
        rank, minor = generic_minor(P.field, rows)
        degree = len(minor)-1
        check(0 <= degree <= rank*entry_bound, "Invalid maximal minor degree.")
        if k == 1 and P.field is F:
            ground_degree = degree
        generic += rank
        degree_sum += degree
        num_orbits += 1
        tuple_count += len(orbit)
        split_src += len(orbit)*sum(2**g.count(TOP) for g in P.inputs)
        split_dst += len(rows)
        for x in by_root:
            y = E.power(x, q**((-shift) % n))
            local = specialized_rank(E, rows, y)
            zero = not evaluate(E, minor, y)
            check(local <= rank and (local == rank or zero), "Unwitnessed local rank drop.")
            if zero:
                witness_zeros.add(x)
            split[x] += local

    check(tuple_count == n**k and (split_src, split_dst) == (src, dst),
          "Orbits failed to partition the matrix.")
    check(generic <= min(src, dst), "Generic ranks exceed physical dimensions.")
    for x, f in by_root.items():
        check(direct[f] == split[x], "A split rank disagrees with its physical matrix.")
    exceptions = {f for f in members if direct[f] != generic}
    exceptional_roots = {x for x, f in by_root.items() if f in exceptions}
    check(len(exceptional_roots) == n*len(exceptions), "Root multiplicity mismatch.")
    check(exceptional_roots <= witness_zeros, "Unwitnessed exceptional irreducible.")
    check(len(witness_zeros) <= degree_sum <= cost*entry_bound,
          "Union of exceptional roots exceeds the degree bound.")
    if ground_degree is not None:
        check(n*len(exceptions) <= ground_degree <= cost//n,
              "Sharper ground-field order-one bound failed.")
    return Audit(k, cost, generic, direct, len(exceptions), num_orbits, degree_sum,
                 len(by_root), cost*entry_bound, ground_degree)


def target_probe(E, alpha):
    """A four-column order-one pencil with nullity dim ker(T - alpha I)."""
    B = Builder(E, 1)
    v, w, z, d = (B.var(0, i) for i in (0, 1, 3, 2))
    B.equation(((v, 1), (w, 1), (z, E.neg[1])), 0)
    B.equation(((v, alpha), (w, 1), (d, E.neg[1])), 0)
    return B.finish()


def coupled_probe(E, alpha, delta):
    """Kernel test for T_1 T_2 - alpha I + delta (I - swap)."""
    B = Builder(E, 2)
    v = B.var()
    w = B.step(B.step(v, 0), 1)
    B.equation(((w, 1), (v, E.add[E.neg[alpha]][delta]),
                (v, E.neg[delta], (1, 0))))
    return B.finish()


def example_probes():
    F = field(2)
    E = extension(F, 7)
    single = target_probe(E, 2)
    yield "extension pencil", F, 7, single
    yield "ground pencil", F, 7, single.restrict(F)
    E = extension(F, 4)
    alpha = next(x for x in range(2, E.order) if E.power(x, 3) == 1)
    yield "permuted product", F, 4, coupled_probe(E, alpha, 2)


if __name__ == "__main__":
    for name, F, n, P in example_probes():
        a = audit(F, n, P)
        print(f"{name}: q={F.order} n={n} k={a.order} w={a.cost}")
        print(f"  generic rank {a.reference}, exceptions {a.exception_count}/{len(a.answers)}")
        print(f"  exceptional roots {n*a.exception_count}, sum of minor degrees {a.degree_sum},"
              f" lemma bound {a.root_bound}")
        if a.ground_minor_degree is not None:
            print(f"  common pencil minor degree {a.ground_minor_degree}")
