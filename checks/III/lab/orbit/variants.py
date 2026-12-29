"""Further checks from Orbit.tex on regular pencils and the two dual models."""

from decoder import Budget, Counter, prefix_roots
from finite import divrem, extension, from_roots, irreducibles, times
from probes import Builder, Matrix, identity, tensor


def primary_probe(F, p, h):
    """Plain order-one block equations for ker p(T)^h."""
    coeff = (1,)
    for _ in range(h):
        coeff = times(F, coeff, p)
    B = Builder(F, 1)
    powers = [B.var()]
    for _ in range(len(coeff)-1):
        powers.append(B.step(powers[-1], 0))
    B.equation(zip(powers, coeff))
    return B.finish()


def classify_regular(F, n, k, ask):
    """Recover the list of (irreducible factor, exponent) with repetitions."""
    if not 1 <= k <= n:
        raise ValueError("Expect 1 <= k <= n.")
    budget = Budget()

    def measure(P):
        budget.charge(*P.dimensions((n,)*4 + (2*n,)))
        return ask(P)

    factors = set()
    for m in range(1, n+1):
        E = extension(F, m)
        counter = Counter(F, n, min(m, k), measure, m=m, cyclic=True)
        for x in prefix_roots(counter):
            orbit = {E.power(x, F.order**i) for i in range(m)}
            p = from_roots(E, sorted(orbit))
            if any(a >= F.order for a in p):
                raise ValueError("Invalid root orbit.")
            factors.add(p)

    return primary_blocks(F, n, factors, measure), budget


def primary_blocks(F, n, factors, measure):
    blocks = []
    for p in sorted(factors):
        nullity = [0]
        for h in range(1, n+1):
            P = primary_probe(F, p, h)
            src, _ = P.dimensions((n,)*4 + (2*n,))
            nullity.append(src - measure(P))
        at_least = []
        for a, b in zip(nullity, nullity[1:]):
            count, rem = divmod(b-a, len(p)-1)
            if rem or count < 0 or (at_least and count > at_least[-1]):
                raise ValueError("Inconsistent primary nullities.")
            at_least.append(count)
        at_least.append(0)
        for h in range(1, n+1):
            blocks.extend([(p, h)] * (at_least[h-1] - at_least[h]))
    if sum((len(p)-1)*h for p, h in blocks) != n:
        raise ValueError("Recovered elementary divisors have the wrong total dimension.")
    return tuple(blocks)


def dual_matrix(oracle, s, d):
    """Build the enlarged rank query. The extra wire is the dual of arm zero."""
    F, n = oracle.F, oracle.sizes[0]
    if oracle.sizes != (n,)*4 + (2*n,):
        raise ValueError("Use the recovered image configuration for dual queries.")
    B = Builder(F, 1)
    v = B.var()
    for _ in range(s):
        v = B.step(v, 0)
    arrows = oracle.expand(B.finish())
    ordinary = tensor(F, (arrows, identity(n)), (0, 1))
    offset = ordinary.nrows
    trace_row = offset + n*n
    cols = []
    for j, col in enumerate(ordinary.cols):
        block, local = divmod(j, n*n)
        entries = list(col)
        if block == 0:  # v_0 - u id = 0
            entries.append((offset+local, 1))
        if block == v and local % (n+1) == 0:  # trace(v_s) - d u = 0
            entries.append((trace_row, 1))
        cols.append(tuple(entries))
    scalar = [(offset+i*(n+1), F.neg[1]) for i in range(n)]
    if d:
        scalar.append((trace_row, F.neg[d]))
    cols.append(tuple(scalar))
    return Matrix(trace_row+1, tuple(cols))


def solve(F, augmented):
    """Square system with one right-hand side, over F."""
    a = [list(row) for row in augmented]
    n = len(a)
    for j in range(n):
        p = next((i for i in range(j, n) if a[i][j]), None)
        if p is None:
            raise ValueError("Singular trace Hankel matrix.")
        a[j], a[p] = a[p], a[j]
        scale = F.mul[F.inv[a[j][j]]]
        a[j] = [scale[x] for x in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                scale = F.mul[F.neg[a[i][j]]]
                a[i] = [F.add[x][scale[y]] for x, y in zip(a[i], a[j])]
    return tuple(row[-1] for row in a)


def recover_dual(F, n, ask):
    """ask(s,d) supplies the rank of dual_matrix at that exponent and value."""
    traces, budget = [], Budget()
    for s in range(2*n):
        width = (1 + 4*s)*n*n + 1
        hits = []
        for d in range(F.order):
            budget.charge(width, width)
            nullity = width - ask(s, d)
            if nullity not in (0, 1):
                raise ValueError("Invalid dual-query nullity.")
            if nullity:
                hits.append(d)
        if len(hits) != 1:
            raise ValueError("Expected exactly one trace value.")
        traces.append(hits[0])
    augmented = [traces[i:i+n] + [F.neg[traces[n+i]]] for i in range(n)]
    return solve(F, augmented) + (1,), tuple(traces), budget


def coeval_matrix(oracle, polynomials):
    """Test relations among p_i(T) via independent identity insertions only."""
    F, n = oracle.F, oracle.sizes[0]
    B = Builder(F, 1)
    initial, relation = [], []
    for p in polynomials:
        v = B.var()
        initial.append(v)
        for i, a in enumerate(p):
            if i:
                v = B.step(v, 0)
            relation.append((v, a))
    B.equation(relation)
    A = tensor(F, (oracle.expand(B.finish()), identity(n)), (0, 1))
    cols = list(A.cols)
    for i, variable in enumerate(initial):
        row = A.nrows + i*n*n
        for j in range(n*n):
            cols[variable*n*n+j] += ((row+j, 1),)
        cols.append(tuple((row+j*(n+1), F.neg[1]) for j in range(n)))
    return Matrix(A.nrows + len(initial)*n*n, tuple(cols))


def recover_coeval(F, n, ask_span, ask_plain):
    """Two batches of ranks. Polynomial trial division is for small examples."""
    first, second = Budget(), Budget()
    powers = tuple((0,)*i + (1,) for i in range(n+1))

    def span(ps):
        if not ps:
            return 0
        vector_width = n*n * sum(1 + 4*(len(p)-1) for p in ps)
        src, dst = vector_width + len(ps), vector_width + n*n
        first.charge(src, dst)
        return len(ps) - (src - ask_span(ps))

    # Batch 1. Include every candidate d before reading the dependence index.
    prefixes = [span(powers[:d+1]) for d in range(n+1)]
    hits = {}
    for d in range(1, n+1):
        for i in range(d):
            omitted = powers[:i] + powers[i+1:d]
            base_rank = span(omitted)
            hits[d, i] = []
            for c in range(F.order):
                p = list(powers[d])
                p[i] = F.neg[c]
                if span(omitted + (tuple(p),)) == base_rank:
                    hits[d, i].append(c)
    d = next((j for j in range(1, n+1) if prefixes[j] == j), None)
    if d is None or any(len(hits[d, i]) != 1 for i in range(d)):
        raise ValueError("No unique minimal polynomial.")
    minimal = tuple(F.neg[hits[d, i][0]] for i in range(d)) + (1,)
    factors = {p for j in range(1, d+1) for p in irreducibles(F, j)
               if not divrem(F, minimal, p)[1]}

    # Batch 2 uses only the factors identified by the first batch.
    def measure(P):
        second.charge(*P.dimensions((n,)*4 + (2*n,)))
        return ask_plain(P)

    return minimal, primary_blocks(F, n, factors, measure), first, second
