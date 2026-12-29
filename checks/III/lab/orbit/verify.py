"""Deterministic finite checks for Orbit.tex. Run with python -B verify.py."""

import unittest
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb

from decoder import Counter, chunks, compile_count, hash_schedule, recover, unit
from finite import digits, extension, field, from_roots, irreducibles, roots
from lower import (audit, coupled_probe, example_probes, generic_minor, rotation,
                   specialized_rank, target_probe)
from probes import TOP, Builder, Matrix, Probe, RankOracle, arms, change_bases, companion, tensor
from variants import (classify_regular, coeval_matrix, dual_matrix, recover_coeval,
                      recover_dual)


def hidden(F, f, seed=29):
    return RankOracle(F, change_bases(F, arms(companion(F, f)), seed))


def direct_count(F, n, xs, filters):
    """Evaluate the requested coordinates on actual roots, without traces."""
    def linear(a, x):
        y = 0
        for c, d in zip(a, digits(x, F.order, n)):
            y = F.add[y][F.mul[c][d]]
        return y
    return sum(all(linear(a, x) == b for a, b in filters) for x in xs)


def block_diagonal(matrices):
    width, cols = 0, []
    for A in matrices:
        cols.extend(tuple((i+width, a) for i, a in col) for col in A.cols)
        width += A.nrows
    return Matrix(width, tuple(cols))


class DirectTests(unittest.TestCase):

    def test_fields_and_frobenius_orbits(self):
        for q, n, count in ((2, 3, 2), (2, 4, 3), (2, 7, 18), (3, 2, 3),
                            (3, 3, 8), (4, 2, 6), (4, 3, 20)):
            F = field(q)
            E = extension(F, n)
            family = tuple(irreducibles(F, n))
            self.assertEqual(len(family), count)
            seen = set()
            for f in family:
                xs = roots(E, f)
                self.assertEqual(len(xs), n)
                self.assertEqual(set(xs), {E.power(xs[0], q**i) for i in range(n)})
                self.assertEqual(from_roots(E, xs), f)
                self.assertTrue(seen.isdisjoint(xs))
                seen.update(xs)
        with self.assertRaises(ValueError):
            field(6)

    def test_pointwise_power_relation_dimensions(self):
        for q, n in ((2, 3), (3, 2), (4, 2)):
            F = field(q)
            for seed, f in enumerate(irreducibles(F, n)):
                A = hidden(F, f, seed).arrows
                for j in (1, 2, 3):
                    powers = [tensor(F, (a,)*j, tuple(range(j))) for a in A]
                    for r in range(1, 5):
                        for subset in combinations(powers, r):
                            stacked = Matrix((2*n)**j, tuple(c for a in subset for c in a.cols))
                            expected = min(2, r)*n if j == 1 else r*n**j
                            if j == 2 and r == 4:
                                expected -= n
                            self.assertEqual(stacked.rank(F), expected)

    def test_reject_invalid_grade_and_permutation(self):
        F = field(3)
        with self.assertRaises(ValueError):
            Probe(F, 1, ((0,),), ((1,),), ((0, 0, 1, (0,)),))
        with self.assertRaises(ValueError):
            Probe(F, 2, ((0, 1),), ((TOP, TOP),), ((0, 0, 1, (1, 1)),))


class LowerTests(unittest.TestCase):

    def test_rotation_including_repeats_and_wraparound(self):
        for n in range(2, 9):
            for k in range(1, 9):
                ceiling = (n+k-1)//k
                for rep in combinations_with_replacement(range(n), k):
                    r = rotation(rep, n)
                    self.assertLessEqual(max((e+r) % n for e in rep), n-ceiling)

    def test_extension_and_restricted_pencils(self):
        audits = [audit(F, n, P) for _, F, n, P in tuple(example_probes())[:2]]
        e, g = audits
        self.assertEqual((e.cost, e.reference, e.degree_sum, e.root_count),
                         (56, 28, 7, 126))
        self.assertEqual((g.cost, g.reference, g.ground_minor_degree), (392, 196, 7))
        self.assertEqual((e.exception_count, g.exception_count), (1, 1))
        self.assertEqual(g.answers, {f: 7*r for f, r in e.answers.items()})
        self.assertEqual(min(e.answers.values()), 27)
        self.assertLess(e.root_bound, e.root_count)
        self.assertLess(g.cost//(7*7), len(g.answers))

    def test_permutation_changes_rank_and_constants_stay_fixed(self):
        _, F, n, P = tuple(example_probes())[-1]
        a = audit(F, n, P)
        E = extension(F, n)
        alpha = next(x for x in range(2, E.order) if E.power(x, 3) == 1)
        b = audit(F, n, coupled_probe(E, alpha, 0))
        self.assertEqual((a.cost, a.reference, a.orbit_count, a.degree_sum),
                         (288, 144, 10, 52))
        self.assertEqual(sorted(a.answers.values()), [143, 143, 144])
        self.assertEqual(sorted(b.answers.values()), [142, 142, 144])
        F = field(3)
        E = extension(F, 3)
        c = audit(F, 3, coupled_probe(E, 3, 3))
        self.assertEqual(sorted(c.answers.values()), [80]*2 + [81]*6)

    def test_rectangular_zero_and_three_slot_orbits(self):
        F = field(2)
        E = extension(F, 3)
        zero = Probe(E, 2, ((3, 3),), ((TOP, TOP),),
                     ((0, 0, 3, (0, 1)), (0, 0, 3, (0, 1))))
        a = audit(F, 3, zero)
        self.assertEqual((a.reference, a.degree_sum, a.exception_count), (0, 0, 0))
        P = Probe(E, 3, ((3, TOP, 0), (1, 3, 2)), ((TOP, TOP, TOP),),
                  ((0, 0, 2, (1, 2, 0)), (0, 0, 5, (0, 1, 2)),
                   (0, 1, 3, (2, 1, 0)), (0, 1, 4, (0, 2, 1))))
        a = audit(F, 3, P)
        self.assertEqual(a.orbit_count, comb(5, 3))
        self.assertGreater(a.reference, 0)
        # A selected maximal minor may vanish without a rank drop.
        rectangular = [[(0, 1), (1,)]]
        self.assertEqual(generic_minor(F, rectangular), (1, (0, 1)))
        self.assertEqual(specialized_rank(F, rectangular, 0), 1)

    def test_generic_reference_can_be_unattainable(self):
        F = field(2)
        E = extension(F, 3)
        B = Builder(E, 1)
        for f in irreducibles(F, 3):
            v = B.var()
            w = B.step(v, 0)
            B.equation(((w, 1), (v, E.neg[roots(E, f)[0]])))
        result = audit(F, 3, B.finish())
        self.assertEqual(result.reference, 30)
        self.assertEqual(list(result.answers.values()), [29, 29])
        self.assertEqual(result.exception_count, 2)

    def test_randomized_first_deviation_by_exhaustive_coins(self):
        F, n = field(2), 7
        E = extension(F, n)
        family = tuple(irreducibles(F, n))
        total = len(family)
        tests = [target_probe(E, roots(E, f)[0]) for f in family]
        table = []
        for f in family:
            oracle = RankOracle(E, arms(companion(F, f)))
            table.append([oracle.rank(P) for P in tests])
        # A coin picks a starting label. Stop on the first deviation from
        # the generic rank. After two misses give the third label as output.
        hits = [0]*total
        for coin in range(total):
            for hidden_index, answers in enumerate(table):
                guess = (coin+2) % total
                for test in (coin, (coin+1) % total):
                    if answers[test] != 4*n:
                        guess = test
                        break
                hits[hidden_index] += int(guess == hidden_index)
        self.assertEqual(hits, [3]*total)
        budget = 2 * sum(tests[0].dimensions((n,)*4 + (2*n,)))
        success = Fraction(sum(hits), total**2)
        bound = Fraction(n + budget, n*total)
        self.assertEqual((success, bound), (Fraction(1, 6), Fraction(17, 18)))
        self.assertLessEqual(success, bound)


class UpperTests(unittest.TestCase):

    def test_ground_and_extension_matrix_counts(self):
        for q, n, k in ((2, 3, 1), (2, 3, 2), (2, 3, 3), (2, 4, 2),
                        (3, 2, 2), (3, 3, 2), (4, 2, 2)):
            F = field(q)
            E = extension(F, n)
            f = tuple(irreducibles(F, n))[-1]
            base = hidden(F, f)
            ext = RankOracle(E, base.arrows)
            xs = roots(E, f)
            u, zero = unit(n, 0), (0,)*n
            mixed = tuple((i+1) % q for i in range(n))
            cases = [(), ((zero, 0),), ((zero, 1),), ((u, 0), (u, 1)),
                     ((u, 1), (u, 1)), ((mixed, q-1),)]
            for filters in cases:
                P = compile_count(F, n, k, filters)
                A, G = ext.expand(P), base.expand(P.restrict(F))
                rank = A.rank(E)
                self.assertEqual(A.ncols-rank, direct_count(F, n, xs, filters))
                self.assertEqual(G.rank(F), n*rank)
                self.assertEqual(G.cost, n*A.cost)
                expected = n**(k+1)*(8*sum(q**s for s in chunks(n, k)) + k + len(filters))
                self.assertEqual(G.cost, expected)

    def test_full_nonadaptive_hash_schedules(self):
        for q, n, queries, cost in ((2, 3, 448, 651456), (3, 2, 63, 26136),
                                    (4, 2, 144, 78208)):
            F = field(q)
            E = extension(F, n)
            family = tuple(irreducibles(F, n))
            if q == 4:
                family = family[-1:]
            fixed = []
            for sample, f in enumerate(family):
                oracle = hidden(F, f, sample+19)
                xs = roots(E, f)
                schedule = iter(enumerate(hash_schedule(F, n, n)))

                def ask(P):
                    j, (_, filters) = next(schedule)
                    if not sample:
                        fixed.append(P)
                    else:
                        self.assertEqual(P, fixed[j])
                    self.assertIs(P.field, F)
                    self.assertEqual(P.order, 2)
                    self.assertTrue(all(p == (0, 1) for _, _, _, p in P.terms))
                    A = oracle.expand(P)
                    rank = A.rank(F)
                    self.assertEqual(A.ncols-rank, n*direct_count(F, n, xs, filters))
                    return rank

                result = recover(F, n, 2, ask)
                self.assertIsNone(next(schedule, None))
                self.assertEqual((result.polynomial, result.roots), (f, xs))
                self.assertEqual((result.budget.queries, result.budget.cost), (queries, cost))

    def test_adaptive_prefix_recovery_and_inconsistent_oracle(self):
        for q, n, k in ((2, 3, 1), (2, 3, 3), (2, 4, 2), (3, 3, 2), (4, 2, 2)):
            F = field(q)
            family = tuple(irreducibles(F, n))
            for f in family if q != 3 else family[-1:]:
                oracle = hidden(F, f)
                result = recover(F, n, k, oracle.rank, "prefix")
                self.assertEqual(result.polynomial, f)
                self.assertLessEqual(result.budget.queries, q*n*n)
        F = field(2)
        oracle = hidden(F, (1, 1, 0, 1))
        with self.assertRaises(ValueError):
            recover(F, 3, 2, lambda P: oracle.rank(P)-1, "prefix")

    def test_raw_noisy_arrows_and_model_nullity(self):
        F, n, k, f = field(2), 3, 2, (1, 1, 0, 1)
        model = hidden(F, f)
        # Direct sum with point-supported summands at each sampled grade.
        padded = tuple(Matrix(A.nrows+1, A.cols + ((),)*(1+i % 2))
                       for i, A in enumerate(model.arrows))
        raw = RankOracle(F, change_bases(F, padded, 241))
        raw_cost = 0

        def ask(P):
            nonlocal raw_cost
            raw_matrix = raw.expand(P.to_top())
            rank = raw_matrix.rank(F)
            A = model.expand(P)
            self.assertEqual(rank, A.rank(F))
            self.assertGreater(raw_matrix.ncols-rank, A.ncols-rank)
            self.assertLessEqual(raw_matrix.cost*n**k, A.cost*max(raw.sizes)**k)
            raw_cost += raw_matrix.cost
            return rank

        result = recover(F, n, k, ask, "prefix")
        self.assertEqual(result.polynomial, f)
        self.assertGreater(raw_cost, result.budget.cost)


class VariantTests(unittest.TestCase):

    def test_trace_pair_recovery_including_zero_initial_trace(self):
        for q, n in ((2, 3), (2, 4), (3, 2), (3, 3), (4, 2)):
            F = field(q)
            for seed, f in enumerate(irreducibles(F, n)):
                oracle = hidden(F, f, seed+37)
                result, traces, budget = recover_dual(
                    F, n, lambda s, d: dual_matrix(oracle, s, d).rank(F))
                self.assertEqual(result, f)
                self.assertEqual(budget.queries, 2*n*q)
                if (q, n) in ((2, 4), (3, 3), (4, 2)):
                    self.assertEqual(traces[0], 0)

    def test_regular_primary_structure_and_trace_collision(self):
        p = (1, 1, 1)
        samples = ((2, [(1, 0, 1, 0, 1)], ((p, 2),)),
                   (2, [p, p], ((p, 1), (p, 1))),
                   (3, [(1, 2, 1), (1, 1)], (((1, 1), 1), ((1, 1), 2))),
                   (4, [(2, 1), (3, 1)], (((2, 1), 1), ((3, 1), 1))))
        for i, (q, polynomials, expected) in enumerate(samples):
            F = field(q)
            T = block_diagonal([companion(F, f) for f in polynomials])
            n = T.nrows
            oracle = RankOracle(F, change_bases(F, arms(T), 42))
            answer, _ = classify_regular(F, n, 2, oracle.rank)
            self.assertEqual(answer, expected)
            if q == 2:
                # The cyclic test removes nilpotent directions and retains
                # geometric multiplicities. A trace-only decoder fails here.
                closed = Counter(F, n, 2, oracle.rank, m=2, cyclic=True)
                self.assertEqual(closed.count(()), (2, 8)[i])
                for s in range(2*n):
                    A = dual_matrix(oracle, s, 0)
                    self.assertEqual(A.ncols-A.rank(F), 1)
                with self.assertRaisesRegex(ValueError, "Singular"):
                    recover_dual(F, n, lambda s, d: dual_matrix(oracle, s, d).rank(F))

    def test_two_batch_recovery_without_trace(self):
        p = (1, 1, 1)
        samples = ((2, [(1, 0, 1, 0, 1)], (1, 0, 1, 0, 1), ((p, 2),)),
                   (2, [p, p], p, ((p, 1), (p, 1))),
                   (3, [(1, 2, 1), (1, 1)], (1, 2, 1), (((1, 1), 1), ((1, 1), 2))),
                   (4, [(2, 1), (3, 1)], (1, 1, 1), (((2, 1), 1), ((3, 1), 1))))
        schedules = []
        for q, polynomials, minimal, expected in samples:
            F = field(q)
            T = block_diagonal([companion(F, f) for f in polynomials])
            oracle = RankOracle(F, change_bases(F, arms(T), 73))
            calls = []

            def ask(ps):
                calls.append(ps)
                return coeval_matrix(oracle, ps).rank(F)

            recovered, blocks, first, second = recover_coeval(F, T.nrows, ask, oracle.rank)
            self.assertEqual((recovered, blocks), (minimal, expected))
            self.assertEqual(first.queries, len(calls))
            self.assertEqual(second.queries, T.nrows*len({f for f, _ in expected}))
            schedules.append(calls)
        self.assertEqual(schedules[0], schedules[1])


if __name__ == "__main__":
    unittest.main(verbosity=2)
