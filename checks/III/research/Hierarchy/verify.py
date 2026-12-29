"""Finite diagnostics for Hierarchy.tex. Run with python -B verify.py."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import prod
from random import Random

rng = Random(813461)


def add(v, w, c=1, p=0):
    for x, a in w.items():
        value = v.get(x, 0) + a * c
        if p:
            value %= p
        if value:
            v[x] = value
        else:
            v.pop(x, None)
    return v


def boundary(chain):
    out = {}
    for face, a in chain.items():
        for i in range(len(face)):
            add(out, {face[:i] + face[i+1:]: a}, (-1)**i)
    return out


def cone(vertex, chain):
    out = {}
    for face, a in chain.items():
        if vertex in face:
            continue
        assert all(r != vertex[0] and c != vertex[1] for r, c in face)
        f = tuple(sorted(face + (vertex,)))
        out[f] = a * (-1)**f.index(vertex)
    return out


def fill(rows, cells, cycle):
    """Integer boundary filling by cell removal on a restricted board."""
    if not cycle:
        return {}
    assert not boundary(cycle)
    t = 2 * len(rows) - 2
    full = sorted(c for c in {c for _, c in cells}
                  if all((r, c) in cells for r in rows))
    reserved = set(full[:t])
    assert len(reserved) == t
    others = sorted(v for v in cells if v[1] not in reserved)
    e = others[0]
    live, result, z = set(cells), {}, dict(cycle)
    for v in others[1:] + [(e[0], c) for c in sorted(reserved)]:
        live.remove(v)
        link = {tuple(x for x in f if x != v): a * (-1)**f.index(v)
                for f, a in z.items() if v in f}
        if link:
            w = fill(rows - {v[0]}, {(r, c) for r, c in live
                                    if r != v[0] and c != v[1]}, link)
            term = cone(v, w)
            add(result, term, -1)
            add(z, boundary(term))
            assert all(v not in face for face in z)
    add(result, cone(e, z))
    assert boundary(result) == cycle
    return result


def subsets(items, limit):
    for i in range(min(limit, len(items)) + 1):
        yield from combinations(items, i)


def weights(L, original, all_labels, to_original, cap):
    I = set(range(original))
    universal = set(range(L))

    @lru_cache(None)
    def weight(B, D):
        assert 2*len(D) + len(B) <= cap
        if set(D) <= I:
            return {tuple((a, a) for a in D): 1}
        cells = {(a, i) for a in D for i in I - set(B)
                 if i in universal or to_original.get(a, a) == i}
        z = {}
        for j in range(len(D)):
            add(z, weight(B, D[:j] + D[j+1:]), (-1)**j)
        w = fill(set(D), cells, z)
        assert sum(w.values()) == 1
        for a in D:
            marginal = {}
            for face, coeff in w.items():
                add(marginal, {tuple(x for x in face if x[0] != a): coeff})
            assert marginal == weight(B, tuple(x for x in D if x != a))
        return w

    for B in subsets(sorted(I), cap):
        for D in subsets(sorted(set(range(all_labels)) - set(B)), (cap-len(B))//2):
            weight(B, D)
    return weight


def deletion(L, duplicate, cap, exhaustive):
    """Check the pair contractions on the transposed systems over the integers."""
    # P labels, two different D labels, then a second copy of the first D.
    dims = (3,)*L + (2, 2, 2)
    orig = L + 2 if duplicate else L
    wt = weights(L, orig, len(dims), {L+2: L} if duplicate else {}, cap)
    letters = [(a, t) for a, d in enumerate(dims) for t in range(d)]
    eigenvalue = {L: 2, L+1: 3, L+2: 2}

    @lru_cache(maxsize=10000)
    def change(word, c):
        left = tuple(i for i in range(c) if word[i][0] >= orig)
        right = tuple(i for i in range(c, len(word)) if word[i][0] >= orig)
        counts = Counter(a for a, _ in word[:c] if a < orig)
        counts2 = Counter(a for a, _ in word[c:] if a < orig)
        B = tuple(a for a in range(orig) if counts[a] != counts2[a])
        D0 = {a for a in range(orig) if counts[a] == counts2[a] != 0}
        result = {word: 1}
        for s in range(1, min(len(left), len(right)) + 1):
            for u in combinations(left, s):
                lu = sorted(word[i][0] for i in u)
                D = tuple(sorted(D0 | set(lu)))
                for v in combinations(right, s):
                    if lu != sorted(word[i][0] for i in v):
                        continue
                    for face, coeff in wt(B, D).items():
                        phi = dict(face)
                        terms = {(): coeff}
                        for i, (a, t) in enumerate(word):
                            b = phi.get(a, a) if a < orig or i in u+v else a
                            images = [(t, 1)]
                            if i < c and a >= L and b < L and t == 1:
                                images.append((2, eigenvalue[a]))
                            terms = {w+((b, t1),): r*s1 for w, r in terms.items()
                                     for t1, s1 in images}
                        add(result, terms)
        return result

    def action(word, position, c, generator):
        a, i = word[position]
        pre = 1+generator if a < L else 1
        factor = eigenvalue[a] if generator and a >= L else 1
        expected, output = ((pre, 0) if position < c else (0, pre))
        if i != expected:
            return {}
        return {word[:position]+((a, output),)+word[position+1:]: factor}

    def intertwines(word, c, position, generator):
        lhs, rhs = {}, {}
        for vector, scalar in action(word, position, c, generator).items():
            add(lhs, change(vector, c), scalar)
        for vector, scalar in change(word, c).items():
            add(rhs, action(vector, position, c, generator), scalar)
        return lhs == rhs

    cases = contractions = swaps = generators = 0
    for size in range(2, cap+1):
        for c in range(1, size):
            words = (product(letters, repeat=size) if size <= exhaustive else
                     (tuple(rng.choices(letters, k=size)) for _ in range(1800)))
            for word in words:
                cases += 1
                output = change(word, c)
                assert output[word] == 1
                level = lambda w: sum(a >= orig for a, _ in w)
                assert all(w == word or level(w) < level(word) for w in output)
                if cases % 73 == 1:
                    for i in range(size-1):
                        if i != c-1:
                            swap = lambda v: v[:i]+(v[i+1], v[i])+v[i+2:]
                            assert {swap(z): a for z, a in output.items()} == change(swap(word), c)
                            swaps += 1
                    for i in range(size if L == 0 else c):
                        for b in (0, 1):
                            assert intertwines(word, c, i, b)
                            generators += 1
                for i, j in product(range(c), range(c, size)):
                    contractions += 1
                    delete = lambda w: w[:i] + w[i+1:j] + w[j+1:]
                    actual = {}
                    for z, a in output.items():
                        if z[i] == z[j] and z[i][0] < orig:
                            add(actual, {delete(z): a})
                    expect = change(delete(word), c-1) if word[i] == word[j] else {}
                    assert actual == expect
    print("insertion", (L, duplicate, cap), "weight systems", wt.cache_info().currsize,
          "input tensors", cases, "pair contractions", contractions,
          "swaps", swaps, "generator actions", generators)
    if not duplicate:
        # Non-module sections genuinely fail to transport an extra dual action.
        assert not intertwines(((L, 0), (L, 0)), 1, 1, 1)


def kernel(n, rows, p):
    """Basis of a nullspace, entries recorded as sparse column vectors."""
    pivots = {}
    for row in rows:
        r = {i: a % p for i, a in row.items() if a % p}
        while r:
            i = min(r)
            if i in pivots:
                add(r, pivots[i], -r[i], p)
            else:
                inv = pow(r[i], -1, p)
                pivots[i] = {j: v*inv % p for j, v in r.items()}
                break
    out = []
    for f in sorted(set(range(n)) - set(pivots)):
        x = {f: 1}
        for j in sorted(pivots, reverse=True):
            a = -sum(x.get(i, 0)*v for i, v in pivots[j].items()) % p
            if a:
                x[j] = a
        out.append(x)
    return out


def project_dim(n, rows, coords, p):
    return (len(kernel(n, rows, p)) -
            len(kernel(n, rows + [{j: 1} for j in coords], p)))



def pointwise(labels, p):
    """Build the actual sum of five tensor-arm maps on a split ordered tuple."""
    j = len(labels)
    dims = dict(P=3, O=1)
    bases = [range(dims.get(a, 2)) for a in labels]
    vectors = list(product(*bases))
    d = len(vectors)
    rows = {}
    for arm in range(5):
        for col, x in enumerate(vectors):
            factors = []
            for a, b in zip(labels, x):
                line = [((0, b), 1)] if arm != 1 else []
                if arm in (1, 2):
                    line.append(((1, b), 1))
                if arm >= 3 and a != 'O' and b == 0:
                    line.append(((1, arm-2 if a == 'P' else 1),
                                 1 if arm == 3 or a == 'P' else a))
                factors.append(line)
            for term in product(*factors):
                dst = tuple(i for i, _ in term)
                rows.setdefault(dst, {})[arm*d+col] = prod(c for _, c in term)
    constraints = list(rows.values())
    cdim = 2**labels.count('P')
    single = sum(isinstance(a, int) for a in labels) * cdim
    pure = len(set(labels)) == 1 and isinstance(labels[0], int)
    if j >= 3:
        assert len(kernel(5*d, constraints, p)) == 2*cdim + single + int(j == 3 and pure)
        return
    # Work in relation coordinates only. Compute the kernels K_i in those
    # coordinates and the eigenvalue tests for equation (square).
    R = kernel(5*d, constraints, p)
    r = len(R)
    pi = [[{i: v[t] for i, v in enumerate(R) if t in v}
           for t in range(k*d, (k+1)*d)] for k in range(5)]
    shared = []
    for k in (0, 3, 4):
        shared.extend(kernel(r, pi[2] + pi[k], p))
    assert len(shared) - len(kernel(len(shared), [
        {i: x[t] for i, x in enumerate(shared) if t in x} for t in range(r)], p)) == 2*cdim
    # Variables are w_0,w_3,w_4 in R, coefficients in J_0, then z.
    z0 = 3*r + len(shared)
    base = []
    for pos, k in enumerate((0, 3, 4)):
        base.extend({pos*r+i: a for i, a in row.items()} for row in pi[k])
        for t, row in enumerate(pi[2]):
            base.append({z0+t: -1, **{pos*r+i: a for i, a in row.items()}})
    for mu in range(p):
        eq = [{i: 1, r+i: -mu, 2*r+i: mu-1,
               **{3*r+t: -x[i] for t, x in enumerate(shared) if i in x}}
              for i in range(r)]
        val = project_dim(z0+d, base+eq, range(z0, z0+d), p)
        expect = int(pure and (mu*(labels[0]-1)-labels[0]) % p == 0)
        assert val == expect, (labels, mu, val, expect)


def determinant_case(d, p, linear, constant):
    """Use a nonzero removed subspace N and arbitrary lifts in V^tensor d."""
    # V has d outside coordinates, two Q coordinates, and one N coordinate.
    n = d+3
    basis = list(product(range(n), repeat=d))
    size = len(basis)
    rows = [{} for _ in range(2*n)]
    z = {}
    for i, word in enumerate(basis):
        sign = (-1)**sum(word[u] > word[v] for u in range(d) for v in range(u+1, d))
        if set(word) == set(range(d)):
            z[i] = sign
        for v in range(n):
            tensor = word+(v,)
            for t in (0, 1):
                if set(tensor) != set(range(d)) | {d+t}:
                    continue
                w = [0, 0]
                w[t] = sign * (-1)**sum(a > v for a in word)
                for power in range(3):
                    for out in (0, 1):
                        rows[2*v+out][power*size+i] = w[out]
                    w = [-constant*w[1], w[0]-linear*w[1]]
    top = {2*size+i: x for i, x in z.items()}
    # Project onto z_2 after imposing z_b = a*z_2.
    for target in (0, 1):
        for a in range(p):
            cut = add({target*size+i: x for i, x in z.items()}, top, -a, p)
            equations = rows + [cut]
            delta = len(kernel(3*size, equations, p)) - len(kernel(3*size, equations+[top], p))
            assert delta == int(a == (constant, linear)[target] % p)


def ambiguities():
    """Enumerate the residual possibilities after discarding degrees <= M/4."""
    seen = collisions = 0
    parts = ((1,), (2,), (1, 1), (3,), (2, 1), (1, 1, 1))
    for m in range(1, 81):
        for size in range(1, 4):
            degrees = range(m//4+1, m//size+1) if size == 1 else range(m//4+1, m+1)
            for ds in combinations_with_replacement(degrees, size):
                if sum(ds) > m:
                    continue
                table = {}
                for blocks in product(parts if size < 3 else ((1,),), repeat=size):
                    weight = sum(d*sum(b) for d, b in zip(ds, blocks))
                    if weight > m:
                        continue
                    seen += 1
                    key = (weight, tuple(max(b) for b in blocks))
                    if key in table:
                        collisions += 1
                        assert size == 2 and ds[0] == ds[1]
                        assert {blocks, table[key]} == {((1, 1), (1,)), ((1,), (1, 1))}
                    table[key] = blocks
    print("large-degree patterns", seen, "ambiguous pairs", collisions)




def moments():
    """Check a Jordan block over several characteristics, including lengths > p."""
    from math import comb, factorial

    def multiply(left, right):
        out = {}
        for (i, j), a in left.items():
            for (u, v), b in right.items():
                if j == u:
                    add(out, {(i, v): a*b}, p=p)
        return out

    def power(x, t):
        value = eye
        for _ in range(t):
            value = multiply(value, x)
        return value

    cases = 0
    for p in (2, 3, 5, 7, 11):
        for n in range(1, p+3):
            eye = {(i, i): 1 for i in range(n)}
            J = {(i+1, i): 1 for i in range(n-1)}
            F = {(i-1, i): i*(n-i) for i in range(1, n)}
            for s in range((p+1)//2):
                h = add(dict(J), eye, 2, p)
                T = add(dict(J), eye, -1, p)
                c = multiply(J, h)
                denom = (-1)**s * factorial(2*s)
                X = add({}, multiply(power(F, s), power(h, s)), pow(denom, -1, p), p)
                Y = dict(X)
                for _ in range(2*s):
                    Y = add(multiply(T, Y), multiply(Y, T), -1, p)
                assert Y == power(c, s)
                for t in (0, 1, 3):
                    out = multiply(multiply(power(T, t), Y), X)
                    tr = sum(a for (i, j), a in out.items() if i == j)
                    expect = ((-1)**t * 2**(2*s) * factorial(s)**2 * comb(n+s, 2*s+1))
                    assert (tr * denom - expect) % p == 0
                    cases += 1
    print("commutator moments", cases)


def transpose(n, rows):
    out = [{} for _ in range(n)]
    for i, row in enumerate(rows):
        for j, a in row.items():
            out[j][i] = a
    return out


def combine(vector, rows):
    z = {}
    for i, v in vector.items():
        add(z, rows[i], v, 2)
    return z


def balanced_pairs():
    """Solve actual high and low equations for a pair of distinct copy labels in F_2."""
    # Each label has one active and one inactive position. The two flag bits
    # specify the order of labels separately in these two variances.
    dims = {'P': 3, 'U': 3, 'D': 2}
    acts = {'P': ({0: 1}, {0: 2}), 'U': ({1: 0}, {2: 0}),
            'D': ({0: 1}, {0: 1})}

    def pair(u, v):
        a, b = dims[u], dims[v]
        states = list(product(range(a), range(a), range(b), range(b), range(2), range(2)))
        index = {s: i for i, s in enumerate(states)}
        H = [{} for _ in states]
        B = [{} for _ in states]
        Cstar = [{} for _ in states]
        for i, (x, y, z, w, r, s) in enumerate(states):
            for e, f, r0, s0 in terms:
                i1, i2 = (e, f) if r == 0 else (f, e)
                l = x if not i1 else acts[u][i1-1].get(x)
                m = z if not i2 else acts[v][i2-1].get(z)
                if l is not None and m is not None:
                    row = index[(l, y, m, w, r ^ r0, s ^ s0)]
                    add(H[row], {i: 1}, p=2)
            for rows, flags in ((B, incoming), (Cstar, outgoing)):
                if (r, s) in flags and z == w:
                    rows[i][a*x+y] = 1
                if (1-r, 1-s) in flags and x == y:
                    rows[i][a*a+b*z+w] = 1
        ker = kernel(len(H), H, 2)
        coker = kernel(len(H), transpose(len(H), H), 2)
        constraints = ([combine(x, B) for x in coker],
                       [combine(y, Cstar) for y in ker])
        return constraints, H, B, Cstar

    def allowed(regular, count, side):
        # Order lower coordinates by regular labels first and D last.
        rows = []
        labels = [regular]*count + ['D']
        for i, j in combinations(range(count+1), 2):
            equations = pairs[(labels[i], labels[j])][0][side]
            for eq in equations:
                rows.append({(i*9+t if t < 9 else j*9+t-9): v for t, v in eq.items()})
        return [{k-count*9: v for k, v in x.items() if k >= count*9}
                for x in kernel(count*9+4, rows, 2) if any(k >= count*9 for k in x)]

    def double(vec):
        return {i+shift: a for shift in (0, 4) for i, a in vec.items()}

    cases = 0
    rhs_count = 0
    for attempt in range(16):
        terms = [(0, 0, 0, 0)]
        if attempt == 1:
            terms.append((0, 0, 1, 1))
        if attempt >= 2:
            terms = [s for s in product(range(3), range(3), range(2), range(2))
                     if rng.randrange(4) == 0]
        incoming = {(0, 0)} | {s for s in product(range(2), repeat=2) if rng.randrange(3) == 0}
        outgoing = {(0, 1)} | {s for s in product(range(2), repeat=2) if rng.randrange(3) == 0}
        pairs = {(u, v): pair(u, v) for u, v in
                 [('P', 'P'), ('P', 'D'), ('U', 'U'), ('U', 'D'), ('D', 'D')]}
        left = allowed('P', 2, 0)
        right = allowed('U', 3, 1)
        conditions, H, B, Cstar = pairs[('D', 'D')]
        n = len(H)
        for side, xs in enumerate((left, right)):
            for v in xs:
                w = double(v)
                assert all(sum(t*w.get(i, 0) for i, t in row.items()) % 2 == 0
                           for row in conditions[side])
        for x in left:
            # The projected input at D must extend to a pair of D copies.
            bvec = combine(double(x), transpose(8, B))
            system = [{**row, **({n: 1} if i in bvec else {})} for i, row in enumerate(H)]
            z = next(v for v in kernel(n+1, system, 2) if n in v)
            del z[n]
            rhs_count += int(bool(bvec))
            for y in right:
                cvec = combine(double(y), transpose(8, Cstar))
                assert sum(v*z.get(i, 0) for i, v in cvec.items()) % 2 == 0
                cases += 1
    print("balanced pairs", cases, "nonzero insertion right sides", rhs_count)
    assert cases and rhs_count



def seed_test():
    """Raw square-zero pencils with infinite, singular and finite terms, in F_2."""
    for copies in (1, 2):
        # Finite companion and zero, infinite length 2, R_1 and its transpose.
        a = [(0, 0), (1, 2), (3, 4), (5, 5)]
        b = [(1, 1), (2, 2), (3, 3), (6, 5)]
        for i in range(copies):
            t = 7+2*i
            a.extend([(t, t), (t+1, t+1)])
            b.extend([(t+1, t), (t, t+1), (t+1, t+1)])
        # The listed pencil has one spare zero column. Embed by X -> Y.
        n = 2*(7+2*copies)
        operators = []
        for pairs in (a, b):
            rows = [{} for _ in range(n)]
            for i, j in pairs:
                rows[n//2+i][j] = 1
            operators.append(rows)
        for _ in range(n//2):
            i, j = rng.sample(range(n), 2)
            for mat in operators:
                add(mat[i], mat[j], p=2)
                for row in mat:
                    if i in row:
                        add(row, {j: 1}, p=2)
        A, B = operators
        assert all(not combine(row, Y) for X in operators for Y in operators for row in X)
        chains = [{**{s*n+i: 1 for i in B[r]}, **{(s+1)*n+i: 1 for i in A[r]}}
                  for s in range(n) for r in range(n) if A[r] or B[r]]
        starts = kernel(n*(n+1), chains, 2)
        ends = kernel(n*(n+1), chains+[{i: 1} for i in range(n)], 2)
        D = [{i: 1 for i in w if i < n} for w in starts]
        N = [{i-n*n: 1 for i in w if i >= n*n} for w in ends]
        d = len(kernel(n, D+N, 2))
        da, na = kernel(n, D, 2), kernel(n, N, 2)
        assert d == 1 and len(na)-d == 1+2*copies

        def slot(i, j, s):
            return (j*n+i) if s else (i*n+j)

        # Variables are v, T_1 v, T_2 v. Do not restrict the latter two.
        eq = [{slot(i, j, s): 1 for i in row}
              for s in (0, 1) for j in range(n) for row in da]
        for s, j in product((0, 1), range(n)):
            for k in range(n):
                if not (A[k] or B[k]):
                    continue
                for x, y in ((0, s+1), (s+1, 2-s)):
                    eq.append({**{x*n*n+slot(i, j, s): 1 for i in B[k]},
                               **{y*n*n+slot(i, j, s): 1 for i in A[k]}})
        zero = [{i*n+j: 1 for i in r for j in t} for r, t in product(na, repeat=2)]
        for cut in (False, True):
            if cut:
                eq.extend({i: 1, i+n*n: 1, i+2*n*n: 1} for i in range(n*n))
            z = len(kernel(3*n*n, eq, 2)) - len(kernel(3*n*n, eq+zero, 2))
            assert z == 2*copies**2 + int(not cut), (n, z)
    print("quotient seed projections", 4)



def partition_test():
    from math import comb

    def partitions(n, cap=None):
        if not n:
            yield ()
        for x in range(min(n, cap or n), 0, -1):
            for tail in partitions(n-x, x):
                yield (x,) + tail

    tested = 0
    for p in (2, 3, 5, 7, 11):
        for active in (False, True):
            limit = p+2 if active else min(8, p+2)
            # Include a statistic for a single unknown partition after the
            # totals have been fixed. Every part is a Jordan block length.
            seen = {}
            for n in range(1, limit+1):
                for part in partitions(n):
                    z = sum((2*i+1)*x for i, x in enumerate(part))
                    s = (p+1)//2 if active else 1
                    b = tuple(sum(comb(a+i, 2*i+1) for a in part) % p for i in range(s))
                    key = (n, part[0], b, z if not active or p == 2 else None)
                    assert key not in seen, (p, active, part, seen[key])
                    seen[key] = part
                    tested += 1
    print("trace and partition signatures", tested)

def main():
    for params in ((0, True, 2, 2), (1, True, 3, 3), (2, True, 4, 4),
                   (3, False, 4, 3), (4, True, 6, 2), (5, False, 6, 2)):
        deletion(*params)
    # The minimal board may have no solution if even the final cell is removed.
    # Two prescribed unit masses in the first column of a 2x2 board cannot
    # extend to signed full injections, since the chosen column always occurs once.
    cases = Counter()
    for p in (3, 5):
        for j in (2, 3, 4):
            for labels in combinations_with_replacement(('P', 'O', *range(2, p)), j):
                pointwise(labels, p)
                cases[j] += 1
    print("split tensor-arm blocks", dict(cases))
    cases = 0
    for p in (2, 3, 5):
        for d in range(3):
            for linear, constant in product(range(p), repeat=2):
                determinant_case(d, p, linear, constant)
                cases += 1
    print("determinant-line cases", cases)
    ambiguities()
    partition_test()
    seed_test()
    moments()
    balanced_pairs()
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
