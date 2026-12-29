"""Finite checks of the subspace complexes of Sections 9 and 14.

All differentials are formed directly in a direct sum of copies of the
ambient vector space. Run python check_cube.py in this directory.
"""
from itertools import combinations, combinations_with_replacement, product
from math import comb
import sys
sys.dont_write_bytecode = True
from check import insert, ker


def rank(vectors, p):
    span = {}
    for v in vectors:
        insert(span, v, p)
    return len(span)


def homology(forms, p):
    n, k = len(forms), len(forms[0])
    dim = []
    differential = [0]
    prev = {}
    for degree in range(n+1):
        level = list(combinations(range(n), degree))
        count, span = 0, {}
        for subset in level:
            cols = [tuple(forms[h][j] for h in subset) for j in range(k)]
            basis = ker(cols, p)
            count += len(basis)
            if not degree:
                continue
            for x in basis.values():
                v = [0] * (len(prev)*k)
                for i in range(degree):
                    j = k*prev[subset[:i] + subset[i+1:]]
                    v[j:j+k] = [(-1)**i * c % p for c in x]
                insert(span, tuple(v), p)
        dim.append(count)
        if degree:
            differential.append(len(span))
        prev = {s: j for j, s in enumerate(level)}
    differential.append(0)
    return tuple(dim[i]-differential[i]-differential[i+1] for i in range(n+1))


def has_circuit(forms, p, k):
    return any(all(rank(test, p) == k for test in combinations(group, k))
               for group in combinations(forms, k+1))


cases = 0
for k in (1, 2, 3):
    for forms in combinations_with_replacement(product((0, 1), repeat=k), 4):
        if rank(forms, 2) < k:
            continue
        values = homology(forms, 2)
        assert all(x == 0 or i == k-1 for i, x in enumerate(values))
        if all(any(f) for f in forms) and has_circuit(forms, 2, k):
            assert values[k-1] > 0
        cases += 1
print('Checked', cases, 'spanning multisets of four binary forms, dimensions 1 to 3.')
for n in (4, 6):
    for k in range(1, n):
        vandermonde = [tuple(pow(t, j, 7) for j in range(k)) for t in range(n)]
        h = homology(vandermonde, 7)
        assert h == tuple(comb(n-2, k-1) if i == k-1 else 0 for i in range(n+1))
        circuit = [tuple(int(i == j) for j in range(k)) for i in range(k)]
        circuit.append((1,)*k)
        circuit.extend([circuit[0]] * (n-k-1))
        h = homology(circuit, 2)
        assert h == tuple(int(i == k-1) for i in range(n+1))
print('Checked 8 Vandermonde lists over F_7 and 8 repeated-circuit lists over F_2.')
