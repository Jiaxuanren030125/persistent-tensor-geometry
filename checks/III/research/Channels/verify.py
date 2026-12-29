"""Deterministic checks for Channels.tex. Python 3.10+, standard library."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod


def check_psd(matrix):
    """Exact symmetric elimination with zero pivots allowed."""
    a = [row[:] for row in matrix]
    for i in range(len(a)):
        assert a[i][i] >= 0
        if not a[i][i]:
            assert all(x == 0 for x in a[i][i:])
            continue
        for j in range(i + 1, len(a)):
            coeff = a[j][i] / a[i][i]
            for k in range(i + 1, len(a)):
                a[j][k] -= coeff * a[i][k]


def paths():
    cases = 0
    for edges in product([Q(1, 5), Q(2, 3), Q(9999, 10000), Q(1)], repeat=4):
        m = len(edges)
        h = range(m + 1)
        kernel = [[prod(edges[min(i, j):max(i, j)], start=Q(1)) for j in h]
                  for i in h]
        check_psd(kernel)
        check_psd([[2 * t * t - t for t in row] for row in kernel])
        for w in [(1, 0, 0, 0, 1), (1, 2, 3, 5, 7), (0, 1, 0, 1, 0)]:
            x = list(map(Q, w))
            for i in reversed(range(m)):
                x[i] += edges[i] ** 2 * x[i + 1]
            energy = x[0] ** 2 + sum((1 - z**4) * t**2
                                     for z, t in zip(edges, x[1:]))
            quadratic = sum(w[i] * w[j] * kernel[i][j]**2 for i in h for j in h)
            assert quadratic == energy >= max(x)**2
            assert sum(w[i] * w[j] * kernel[i][j]
                       for i, j in combinations(range(m), 2)) <= energy
            assert sum(w[i] * kernel[i][m] for i in range(m))**2 <= 2 * energy
            cases += 1
    eps = Q(1, 64)
    assert 5 * (230 * eps**2 + Q(1, 2) * eps) < Q(1, 2)
    k = Q(1, 3000)
    d = 1 + 9*k
    assert 9*d*d + d**3/(2*k) + (27*d)**2 < 50**2
    print("Path profiles", cases, "including identity edges")


def stats(p):
    a, b, c, d = p
    x = a+b-c-d, a-b+c-d, a-b-c+d
    m = sum(z*z for z in x)
    return m, prod(x), m*m


def sensors():
    laws = [tuple(Q(x, 6) for x in p)
            for p in combinations_with_replacement(range(7), 4) if sum(p) == 6]
    laws.append((Q(1, 4),) * 4)
    for p in laws:
        t = 1-4*min(p)
        if t:
            w = [(z - (1-t)/4)/t for z in p]
            assert min(w) >= 0 and sum(w) == 1
            for i in range(4):
                assert sum(4*w[j] * (t*(i == j)+(1-t)/4)
                           for j in range(4)) == 4*p[i]
            assert 3*t*t <= 9*stats(p)[0]
    for p, q in product(laws, repeat=2):
        b, h, f = stats(p)
        c, k, g = stats(q)
        m, z, t, mass = [Q(0)] * 4
        for r in permutations(q):
            weights = [4*x*y for x, y in zip(p, r)]
            total = sum(weights)
            if total:
                u, v, w = stats([x/total for x in weights])
                m += total*u/24
                z += total*v/24
                t += total*w/24
                mass += total/24
        assert mass == 1
        assert b+c-m <= 5*(abs(h)*c + b*abs(k))
        assert abs(z) <= abs(h) + abs(k) + 460*b*c
        assert t <= f+g+24000*b*c
        assert m >= max(b, c)
        if max(b, c) < 3:
            odds = b/(3-b) + c/(3-c)
            assert m*(1+odds) >= 3*odds
    print("Symmetric posterior products", len(laws)**2)


def rank_mod(vectors, prime=1009):
    basis = {}
    for v in vectors:
        col = list(v)
        for i, entry in enumerate(col):
            if entry % prime == 0:
                continue
            if i not in basis:
                inv = pow(entry, -1, prime)
                basis[i] = [(inv*x) % prime for x in col]
                break
            for j, x in enumerate(basis[i]):
                col[j] = (col[j]-entry*x) % prime
    return len(basis)


def tensor_table():
    primes = [[2, 3, 5, 7], [11, 13, 17, 19]]
    for q in (3, 4):
        group = list(permutations(range(q)))
        g = len(group)
        ranks = set()
        for z in product(range(q), repeat=2):
            rank = 0
            for pi, sigma in product(group, repeat=2):
                vectors = [(1, 0, 0, 0), (0, 0, 0, 1)]
                for i, color in enumerate(z):
                    a, b = primes[i][pi[color]], primes[i][sigma[color]]
                    vectors.append((1, b, a, a*b))
                rank += rank_mod(vectors)
                if z in ((0, 0), (0, 1)):
                    assert all(rank_mod(triple) == 3
                               for triple in combinations(vectors, 3))
            expected = g*g // (q if z[0] == z[1] else q*(q-1))
            assert 4*g*g-rank == expected
            ranks.add(rank)
        print("Tensor ranks for", q, "colors", sorted(ranks))



def field_slopes():
    orbits = 0
    for prime, q, k in product((2, 3, 5), (3, 4, 5), (2, 4, 9)):
        step = 4*q*k*(q+1)
        m = 1
        while prime**m <= (k+1)*step + 1:
            m += 1
        period = prime**(2*m)-1
        entries = [[step*i + b*(k*q+i) for b in range(1, q+1)]
                   for i in range(1, k+1)]
        for first, second in combinations(entries, 2):
            residues = {(y-x)*prime**h % period
                        for x, y, h in product(first, second, range(2*m))}
            assert len(residues) == q*q*2*m and 0 not in residues
            orbits += q*q
    print("Prime-field Frobenius orbits", orbits)


def partition(values):
    names = {}
    return tuple(names.setdefault(a, len(names)) for a in values)


def centers():
    # Units are half-steps. The first reference imposes the onset lower bound.
    life = (2, 4, 8, 12)
    words = sorted({partition(z) for z in product(range(3), repeat=4)})
    heights = range(5)
    shifts = range(9)

    def distance(x, y):
        return max((min(life[i], life[j]) for i, j in combinations(range(4), 2)
                    if (x[i] == x[j]) != (y[i] == y[j])), default=0)

    def stage(t, s, p):
        a = min(t//2, s)
        return int(p >= a) + int(p >= t-a)

    # At each candidate delay directly test both inclusions of anchor stages.
    required = {}
    for r, s, h in product(heights, heights, shifts):
        forced = set()
        valid = True
        for i, t in enumerate((*life, 12)):
            for p, (u, v) in product(range(t+1), [(r, s), (s, r)]):
                a, b = stage(t, u, p), stage(t, v, p+h)
                if a > b:
                    valid = False
                if i < 4 and a == b == 1:
                    forced.add(i)
        if valid:
            required[r, s, h] = forced
    cases = 0
    distances = {}
    for x, y, r, s in product(words, words, heights, heights):
        d = distance(x, y)
        expected = max(abs(r-s), d-r-s)
        actual = next(h for h in shifts if (r, s, h) in required and
                      any(all(pi[x[i]] == y[i] for i in required[r, s, h])
                          for pi in permutations(range(3))))
        assert actual == expected
        if s == 0:
            distances[x, r, y] = actual
        cases += 1
    for exponent in range(4):
        mass = {x: (i+1)**exponent for i, x in enumerate(words)}
        z = sum(mass.values())
        risk = min(sum(mass[y] * distances[x, r, y] for y in words)
                   for x, r in product(words, heights))
        integral = Q(0)
        for threshold in shifts[:-1]:
            probs = defaultdict(int)
            for y in words:
                key = partition(y[i] for i in range(4) if life[i] > threshold)
                probs[key] += mass[y]
            integral += min(Q(z, 2), z-max(probs.values()))
        assert risk == integral
    print("Center and delay comparisons", cases, "and four weighted medians")


def branch(trunk, a, b):
    def edge(t, i, j):
        return t*(i == j)+(1-t)/4
    ans = {}
    for y, z in product(range(4), repeat=2):
        coeff = [sum(edge(trunk, i, x)*edge(a, x, y)*edge(b, x, z)
                     for x in range(4)) for i in range(4)]
        ans[y, z] = (sum(coeff)/4, [t/sum(coeff) for t in coeff])
    assert sum(u for u, _ in ans.values()) == 1
    return ans



def schedules(joint):
    # Exact balanced-prior gains on all 5-query terminal histories.
    edges = list(combinations(range(4), 2))
    probs = [([3 if labels[i] == labels[j] else 1 for i, j in edges], a, b)
             for labels, (a, b) in joint.items()]
    best = {}
    rows = []
    for omitted in range(6):
        chosen = [i for i in range(6) if i != omitted]
        sq, acc = Q(0), Q(0)
        for bits in product(range(2), repeat=5):
            a, b = Q(0), Q(0)
            for weights, x, y in probs:
                likelihood = Q(prod(weights[e] if t else 4-weights[e]
                                    for e, t in zip(chosen, bits)), 4**5)
                a += x*likelihood
                b += y*likelihood
            score = (3*a-b)**2/(6*(3*a+b)), abs(3*a-b)/3
            mask = bits[:omitted]+(-1,)+bits[omitted:]
            best[mask] = score
            sq += score[0]
            acc += score[1]
        rows.append((10**9*sq//1, 73728*acc))
    assert rows == [(2946766, 3278), (2962644, 3268), (2382185, 3135),
                    (2792885, 3191), (1565280, 2327), (2912339, 3260)]
    # Each objective independently maximizes its sum over the two continuations.
    for count in reversed(range(5)):
        for mask in product((-1, 0, 1), repeat=6):
            if mask.count(-1) != 6-count:
                continue
            best[mask] = tuple(
                max(sum(best[mask[:i]+(bit,)+mask[i+1:]][j] for bit in (0, 1))
                    for i in range(6) if mask[i] == -1)
                for j in range(2))
    v, u = best[(-1,)*6]
    assert 10**9*v//1 == 3023614 and u*73728 == 3278
    print("Five-query schedules 6, adaptive states", len(best),
          "scaled adaptive gains", 10**9*v//1, int(73728*u))


def paired():
    trees = branch(Q(1, 3), Q(1, 2), Q(3, 4)), branch(Q(1), Q(1, 4), Q(2, 3))
    m = [sum(pr*stats(p)[0] for pr, p in t.values()) for t in trees]
    joint = defaultdict(lambda: [Q(0), Q(0)])
    local = defaultdict(lambda: [Q(0), Q(0)])
    for (x, (u, px)), (y, (v, py)) in product(*[r.items() for r in trees]):
        a = sum(t*s for t, s in zip(px, py))
        for table, key in ((joint, partition(x+y)), (local, (partition(x), partition(y)))):
            table[key][0] += u*v*a
            table[key][1] += u*v*(1-a)
    assert all(3*a == b for a, b in local.values())
    assert sum(max(a, b) for a, b in joint.values()) == Q(3, 4)
    gain = sum((3*a-b)**2 / (16*(a+b)) for a, b in joint.values())
    assert gain == prod(m)/48 > 0
    balanced = sum(max(2*a, 2*b/3) for a, b in joint.values()) - Q(1, 2)
    assert balanced == sum(abs(3*a-b)/3 for a, b in joint.values()) > 0
    schedules(joint)
    print("Named outcomes 256, anonymous outcomes", len(joint),
          "squared gain", gain, "balanced excess", balanced)


def projections():
    letters = list(product(range(3), repeat=3))
    rates = (Q(1, 2), Q(2, 3), Q(1, 3))
    w = {x: Q(3, 2) * (x[0] != x[1]) for x in letters}
    f = {x: int(len(set(x)) == 3) for x in letters}
    mean = sum(w[x]*f[x] for x in letters)/27
    for blocks in [[(0, 1, 2)], [(0, 2), (1,)], [(0,), (1,), (2,)]]:
        def key(x):
            return tuple(partition(x[i] for i in block) for block in blocks)
        g = {}
        for x in letters:
            orbit = [z for z in letters if key(z) == key(x)]
            g[x] = sum(w[z]*(f[z]-mean) for z in orbit)/len(orbit)
        modes = {}
        psi = Q(0)
        for size in range(4):
            for subset in combinations(range(3), size):
                u = {}
                for x in letters:
                    u[x] = sum(g[z] for z in letters if all(x[i] == z[i] for i in subset))
                    u[x] /= 3**(3-size)
                    u[x] -= sum(v[x] for t, v in modes.items() if set(t) < set(subset))
                modes[subset] = u
                psi += sum(a*a for a in u.values())*prod(rates[i]**2 for i in subset)/27
        observed = defaultdict(lambda: [Q(0), Q(0), Q(0)])
        for x, y in product(letters, repeat=2):
            pr = prod((1-r)/3+r*(a == b) for r, a, b in zip(rates, x, y))/27
            entry = observed[key(y)]
            entry[0] += pr
            entry[1] += pr*w[x]
            entry[2] += pr*w[x]*(f[x]-mean)
        assert sum(b*b/p for p, _, b in observed.values()) == psi
        delta = sum(b*b/a for _, a, b in observed.values() if a)
        assert psi/max(w.values()) <= delta and delta**2 <= (1-mean)**2 * psi
        if len(blocks) == 3:
            assert psi == 0
        print("Observation groups", blocks, "energy", psi, "gain", delta)


def coefficients():
    # Sum the cubic deficit one merge at a time and compare with the closed form.
    for h, f, count in product((Q(-1, 4), Q(1, 3), Q(3)), (Q(2), Q(5, 3)), range(1, 40)):
        total = Q(0)
        for j in range(1, count):
            h_j = j*h + Q(j*(j-1), 3)
            f_j = j*f + Q(5*j*(j-1), 3)
            total += 4*(h_j+j*h)-(f_j+j*f)/3
        target = count*(count-1)*(4*h-f/3) + Q(7*count*(count-1)*(count-2), 27)
        assert total == target
    # Check against the Mossel-Sly-Sohn preprint (106) in m = 4x units.
    for u, tail in product(range(2, 14), (0, 3, 11)):
        d = u*u
        pmf = [(1, Q(tail, d+tail-1)), (d+tail, Q(d-1, d+tail-1))]
        j2 = sum(q*j*(j-1) for j, q in pmf)
        j3 = sum(q*j*(j-1)*(j-2) for j, q in pmf)
        f2, f3 = j2/d**2, j3/d**3
        kappa = 7*f3/27 + f2**2*(Q(4, 3*(u-1))-Q(5, 9*(d-1)))
        g4 = Q(16, 9*d**3)*(j2*j2*(Q(5, d*(d-1))-Q(12, d*(u-1)))-7*j3/3)
        assert kappa == -g4/16 > 0
    print("Cubic accumulations 234 and offspring coefficients 36")


def sampling():
    # Exact terminal-segment checks on every edge assignment on an 8-leaf tree.
    paths = {x: (x//4, x//2, x) for x in range(8, 16)}
    cases = 0
    for assignment in product((2, 3), repeat=14):
        # Edge parameters have numerator 2 or 3, denominator 4.
        numerators = (0, 0, *assignment)
        segments = []
        for leaf, path in paths.items():
            prodnum, denom = 1, 1
            for i in (2, 1, 0):
                prodnum *= numerators[path[i]]
                denom *= 4
                if 2*prodnum <= denom:
                    break
            segment = path[i:]
            assert 2*prodnum <= denom
            assert 2*prod(numerators[j] for j in segment[1:]) > 4**(len(segment)-1)
            segments.append(segment)
        active = sorted(segments, key=len)
        chosen = []
        while active:
            a, *rest = active
            chosen.append(a)
            active = []
            for s in rest:
                if set(s).intersection(a):
                    assert a[0] in s
                else:
                    active.append(s)
        assert all(any(a[0] in path for a in chosen) for path in paths.values())
        cases += 1
    # Discrete concavity after an edge. Square twice, testing signs first.
    concavity = 0
    for r in [Q(1, 16), Q(3, 5), Q(99, 100), Q(1)]:
        def value2(x):
            return r*r*x*x/(1+(1-r*r)*x*x)
        for i, j, k in combinations_with_replacement(range(21), 3):
            if j-i >= k-j:
                a, b, c = map(lambda t: value2(Q(t, 3)), (i, j, k))
                gap = 4*b-a-c
                assert gap >= 0 and gap**2 >= 4*a*c
                concavity += 1
    # Exact induced reporting probabilities from a noisy reference table.
    for low, high in combinations([Q(0), Q(1, 5), Q(3, 4), Q(1)], 2):
        for truth, output in product(range(4), repeat=2):
            pr = Q(0)
            for chosen in range(4):
                p = high if chosen == truth else low
                pr += (p if chosen == output else (1-p)/3)/4
            t = (high-low)/3
            assert pr == (1-t)/4 + t*(truth == output)
    print("Reference covers", cases, "concavity tests", concavity, "response laws 96")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization so that assertions are enabled.")
    for check in (paths, sensors, tensor_table, field_slopes, centers, paired, projections, sampling, coefficients):
        check()
    print("All finite checks passed.")
