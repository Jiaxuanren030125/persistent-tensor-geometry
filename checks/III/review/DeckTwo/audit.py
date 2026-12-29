"""Independent small exact checks, separate from the asymptotic arguments."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def check_marked(n, d, p, v):
    """Compare symbolic monomial coefficients against all three-state masks."""
    a, b = p.numerator, p.denominator
    u, w = v.numerator, v.denominator
    weights = ((b-a)*w, a*(w-u), a*u)
    direct = Counter()
    for mask in product(range(3), repeat=d*n):
        mass = prod(weights[x] for x in mask)
        if not mass:
            continue
        selected = [tuple(i+1 for i in range(n) if mask[n*j+i]) for j in range(d)]
        visible = [tuple(r+1 for r, i in enumerate(axis) if mask[n*j+i-1] == 2)
                   for j, axis in enumerate(selected)]
        cells = tuple(product(*visible))
        for size in range(1, 4):
            for ranks in combinations(cells, size):
                supplied = tuple(tuple(axis[r-1] for axis, r in zip(selected, cell))
                                 for cell in ranks)
                direct[ranks, supplied] += mass

    expected = Counter()
    tests = 0
    for size in range(1, 4):
        for ranks in combinations(product(range(1, n+1), repeat=d), size):
            tests += 1
            projections = [sorted({r[j] for r in ranks}) for j in range(d)]
            k = sum(map(len, projections))
            ordinary_mass = 0
            for lists in product(*(combinations(range(1, n+1), len(R))
                                   for R in projections)):
                numerator = 1
                for R, I in zip(projections, lists):
                    numerator *= b**(n-I[-1])
                    for prev_i, i, prev_r, r in zip((0,)+I, I, [0]+R, R):
                        gap, order = i-prev_i, r-prev_r
                        if gap < order:
                            numerator = 0
                            break
                        numerator *= comb(gap-1, order-1)*a**order*(b-a)**(gap-order)
                if numerator:
                    ordinary_mass += numerator
                    supplied = tuple(tuple(I[R.index(r)] for I, R, r in
                                           zip(lists, projections, cell)) for cell in ranks)
                    expected[ranks, supplied] += numerator * u**k * w**(n*d-k)
            assert ordinary_mass <= b**(d*n)
    assert direct == expected
    print('marked', n, d, p, v, 'tests', tests, 'nonzero coefficients', len(expected))


def check_principal(n, d, k):
    """Weight each principal-card projection by the probability of its union pattern."""
    K = d*k
    count = comb(n, k)**d
    p_union = {s: F(comb(n, s), count*comb(K, s)*comb(n, K)) for s in range(k, K+1)}
    law = Counter()
    for card in combinations(range(n), K):
        for axes in product(combinations(range(K), k), repeat=d):
            s = len(set().union(*axes))
            original = tuple(tuple(card[i] for i in axis) for axis in axes)
            law[original] += p_union[s]
    assert len(law) == count and set(law.values()) == {F(1, count)}
    print('principal', n, d, k, 'uniform ordinary tuples', count)


def inverse_det(matrix):
    """Gauss-Jordan elimination on a positive definite integer matrix."""
    n = len(matrix)
    work = [list(map(F, row)) + [F(i == j) for j in range(n)]
            for i, row in enumerate(matrix)]
    det = F(1)
    for j, row in enumerate(work):
        pivot = row[j]
        assert pivot > 0
        det *= pivot
        work[j] = [x/pivot for x in row]
        for i, other in enumerate(work):
            if i != j and other[j]:
                work[i] = [x-other[j]*y for x, y in zip(other, work[j])]
    return [row[n:] for row in work], det


def check_dense(n, d, t):
    """Recompute exact Gram matrices at each deletion, using local degree t."""
    indices = list(product(range(t+1), repeat=d))
    vectors = {x: tuple(prod(z**a for z, a in zip(x, e)) for e in indices)
               for x in product(range(n), repeat=d)}
    initial = len(vectors)
    previous, removed = None, []
    while True:
        columns = list(zip(*vectors.values()))
        gram = [[sum(x*y for x, y in zip(a, b)) for a in columns] for b in columns]
        inverse, det = inverse_det(gram)
        if previous is not None:
            assert det == previous*(1-removed[-1])
        else:
            initial_det = det
        previous = det
        def leverage(v):
            return sum(x*sum(y*z for y, z in zip(row, v)) for x, row in zip(v, inverse))
        scores = {x: leverage(v) for x, v in vectors.items()}
        assert sum(scores.values()) == len(indices)
        h = max(scores, key=scores.get)
        if 2*scores[h] <= 1:
            break
        removed.append(scores[h])
        del vectors[h]
    assert removed and len(vectors)*2 >= initial and det*2**len(removed) < initial_det
    print('dense', n, d, t, 'remaining', len(vectors), 'of', initial,
          'max final leverage', scores[h])


if __name__ == '__main__':
    for n, d in ((3, 2), (2, 3)):
        for p, v in ((F(2, 3), F(3, 5)), (F(1), F(2, 5)), (F(1, 7), F(1))):
            check_marked(n, d, p, v)
    check_principal(7, 3, 2)
    check_principal(6, 4, 1)
    check_dense(8, 2, 2)
    check_dense(6, 3, 2)
    assert 2*798**1000 < 800**1000
