"""Independent audit of the PlaneBoxes construction. Run python -B check.py."""
from collections import Counter, defaultdict, deque
from itertools import pairwise, permutations, product

ROOTS = {tuple(int(i == j) - int(i == k) for i in range(4))
         for j, k in permutations(range(4), 2)}


def offset(p, d):
    return tuple(a + b for a, b in zip(p, d))


def local(c, i, xyz, mass=-2):
    v = tuple(xyz[(j - i) % 3] for j in range(3))
    return offset((*v, mass - sum(v)), (96*c, 0, 0, -96*c))


def branch(port, h):
    c, i, kind = port
    if kind == 'a':
        t = (16, 16, 48)[i]
        nodes = [local(c, i, (-3, 0, 0)), local(c, i, (-t, 0, 0))]
        if i:
            nodes.append(offset(nodes[-1], [(-8, 0, 0, 8), (32, 0, 0, -32)][i-1]))
    else:
        t = (32, 16, 16)[i]
        nodes = [local(c, i, (-2, 1, 1)), local(c, i, (-t, t-1, 1))]
    x, y, *_ = nodes[-1]
    return nodes + [local(0, 0, (x, y, h)), local(0, 0, (x, 64, h))]


def route(u, v, f):
    """Clip precisely the corners with a root chord and check the whole root graph."""
    assert u[0] != v[0]
    h = 64 + 16*f
    return clip(branch(u, h) + branch(v, h)[::-1])


def clip(corners):
    path, spans = [corners[0]], []
    for a, b in pairwise(corners):
        spans.append([(min(x, y), max(x, y)) for x, y in zip(a[:3], b[:3])])
        diff = tuple(y-x for x, y in zip(a, b))
        length = max(diff)
        step = tuple(t//length for t in diff)
        assert length >= 8 and step in ROOTS
        if len(path) > 1 and offset(step, prev) in ROOTS:
            path.pop()
        path.extend(tuple(x+i*d for x, d in zip(a, step)) for i in range(1, length+1))
        assert path[-1] == b
        prev = step
    for i, segment in enumerate(spans):
        for other in spans[:max(i-1, 0)]:
            assert any(max(l-b, a-r) >= 8 for (l,r),(a,b) in zip(segment, other))
    seen = set()
    for prev, p in pairwise(path):
        seen.add(prev)
        assert p not in seen
        assert {offset(p, r) for r in ROOTS} & seen == {prev}
    return path


def construct(clauses):
    # Labels internal to the checker are distinct from the eventual integer coordinates.
    P, Z, uses, paths = {}, {}, defaultdict(list), []
    for c, clause in enumerate(clauses * 2):
        P[c,0,'U'] = local(c, 0, (0,0,0))
        Z[c,0,'C'] = local(c, 0, (0,0,0), 0)
        for i, lit in enumerate(clause):
            P[c,i,'V'] = local(c, i, (-1,-1,1))
            P[c,i,'a'] = local(c, i, (-1,0,0))
            P[c,i,'b'] = local(c, i, (-2,-1,0), -3)
            Z[c,i,'D'] = local(c, i, (-1,1,1), 0)
            Z[c,i,'T'] = local(c, i, (0,0,1), 0)
            if c < len(clauses):
                for d in (c, c + len(clauses)):
                    uses[abs(lit)].append([(d,i,k) for k in ('ar' if lit > 0 else 'ra')])
    for var in sorted(uses):
        cycle = uses[var]
        for (_, u), (v, _) in zip(cycle, cycle[1:]+cycle[:1]):
            f = len(paths) + 1
            row = route(u,v,f)
            X = [(f,j,'p') for j in range(len(row))]
            if u[2] == 'r':
                X[0] = u
            if v[2] == 'r':
                X[-1] = v
            P.update(zip(X,row))
            if u[2] == 'a':
                X = [u, (*u[:2],'b')] + X
            if v[2] == 'a':
                X.extend([(*v[:2],'b'),v])
            Y = [(f,j,'e') for j in range(len(X)-1)]
            for y, (l,r) in zip(Y,pairwise(X)):
                Z[y] = tuple(map(max,P[l],P[r]))
            paths.append((X,Y))
    assert len(P) == len(Z) == len(set(P.values())) == len(set(Z.values()))
    assert len(paths) == 6*len(clauses)
    return P, Z, paths


def directed(P, Q, t, direction):
    """Return every permitted bit per row by ordered sweeps, including strict overlap."""
    mask = [(1 << len(P))-1] * len(Q)

    def intersect(i,j,sgn,cut):
        # Select sgn*p[i] <= sgn*q[j]+cut for every query q.
        points = sorted((sgn*p[i],a) for a,p in enumerate(P))
        queries = sorted((sgn*q[j]+cut,b) for b,q in enumerate(Q))
        pos, bits = 0, 0
        for threshold, b in queries:
            while pos < len(points) and points[pos][0] <= threshold:
                bits |= 1 << points[pos][1]
                pos += 1
            mask[b] &= bits
    for i in range(4):
        intersect(i,i,direction,t)
    free = tuple(mask)
    for i in range(2):
        if direction == -1:
            intersect(i,i+2,1,-t-1)
        else:
            intersect(i+2,i,-1,-t-1)
    assert free == tuple(mask)
    return mask


def positions(bits):
    while bits:
        yield (bits & -bits).bit_length()-1
        bits &= bits-1


def sweep(P,Z):
    # Double actual grades once more so that odd t checks half-integral shifts.
    p = [tuple(4*x for x in pt) for pt in P.values()]
    q = [tuple(4*x-2 for x in pt) for pt in Z.values()]
    low = min(map(min,p+q))
    H = max(map(max,p+q))-low
    def corners(pts):
        return [offset(pt,(-low,-low,H+20-low,H+20-low)) for pt in pts]
    p,q = corners(p), corners(q)
    assert all(max(v[:2]) <= H < H+12 < min(v[2:]) for v in p+q)
    X = list(P)
    masks = []
    for sgn in (-1,1):
        for t in range(7):
            bits = directed(p,q,t,sgn)
            if t < 2:
                assert not any(bits)
            elif t == 2:
                base = bits
            elif t < 6:
                assert base == bits
            else:
                assert all(a & b == a for a,b in zip(base,bits))
        masks.append({y:{X[i] for i in positions(b)} for y,b in zip(Z,base)})
        if sgn == -1:
            at_three = bits
        else:
            for y,a,b in zip(Z,at_three,bits):
                if y[2] == 'C':
                    assert (y[0],0,'U') in {X[i] for i in positions(a & b)}
    return masks


def audit_masks(m,paths,A,B):
    # The central rows of T and the first edge use equalities stronger than needed.
    for c in range(m):
        def slots(names):
            return {(c,i,k) for i in range(3) for k in names}
        u = {(c,0,'U')}
        assert A[c,0,'C'] == slots('Va') and B[c,0,'C'] == slots('ab') | u
        for i in range(3):
            ar = {(c,i,k) for k in 'ar'}
            v = (c,i,'V')
            assert A[c,i,'D'] == ar | u
            assert B[c,i,'D'] == ar | {v,(c,(i-1)%3,'V')}
            assert A[c,i,'T'] == u | {v,(c,i,'a'),(c,(i+1)%3,'a')}
            assert B[c,i,'T'] == u | {v} | slots('a')
    for X,Y in paths:
        outside = set().union(*(B[y] for y in Y))-set(X)
        assert not any(A[y] & outside for y in Y)
        for y, (l,r) in zip(Y,pairwise(X)):
            assert {l,r} <= A[y] & B[y]
            if 'a' in (l[2],r[2]):
                c,i,_ = l if l[2]=='a' else r
                assert B[y] == {l,r,(c,(i-1)%3,'b')}
                assert A[y] == {(c,k,t) for k in range(3) for t in 'aV'} | {(c,i,'b')}
            else:
                assert B[y] == {l,r}
                if 'b' in (l[2],r[2]):
                    assert A[y] == {l,r}
    deg = tuple(n for D in (A,B) for n in
                (max(map(len,D.values())), max(Counter(x for r in D.values() for x in r).values())))
    assert max(deg) == 7
    return deg


def matching_size(G):
    """Maximum cardinality by successive augmenting paths."""
    owner = {}
    def augment(start):
        via = {start: None}
        todo = deque([start])
        while todo:
            y = todo.popleft()
            for x in G[y]:
                if x not in owner:
                    while True:
                        owner[x] = y
                        if via[y] is None:
                            return
                        y,x = via[y]
                nxt = owner[x]
                if nxt not in via:
                    via[nxt] = (y,x)
                    todo.append(nxt)
    for y in G:
        augment(y)
    return len(owner)


def singleton_pairs(reserved, paths, m):
    pairs = {}
    for X, Y in paths:
        assert (X[0] in reserved) != (X[-1] in reserved)
        pairs.update(zip(Y,X[1:] if X[0] in reserved else X[:-1]))
    for c in range(m):
        for i in range(3):
            pairs[c,i,'T'] = (c,i,'V')
            pairs[c,i,'D'] = (c,i,'a' if (c,i,'a') in reserved else 'r')
    return pairs


def witness(pairs,J,A,B):
    """Check supports and both complete integer products in the actual grade lists."""
    forward = {y:{x:1} for y,x in pairs.items()}
    reverse = {x:{y:1} for y,x in pairs.items()}
    for c in J:
        i = next(i for i in range(3) if pairs[c,i,'D'][2] == 'a')
        a,u,v = (c,i,'a'), (c,0,'U'), (c,i,'V')
        C,D,T = (c,0,'C'), (c,i,'D'), (c,i,'T')
        forward[C],forward[D],forward[T] = {a:1,v:-1},{a:1,u:-1},{a:-1,u:1,v:1}
        reverse[a],reverse[u],reverse[v] = {C:1,D:1,T:1},{C:1,T:1},{D:1,T:1}
    assert len(forward) == len(reverse) == len(pairs)+len(J)
    assert all(x in A[y] for y,r in forward.items() for x in r)
    assert all(x in B[y] for x,r in reverse.items() for y in r)
    for M,N in [(forward,reverse),(reverse,forward)]:
        for y,row in M.items():
            result = defaultdict(int)
            for x,value in row.items():
                for z,w in N[x].items():
                    result[z] += value*w
            assert result.pop(y) == 1 and not any(result.values())


def audit_formula(clauses):
    P,Z,paths = construct(clauses)
    A,B = sweep(P,Z)
    m = 2*len(clauses)
    deg = audit_masks(m,paths,A,B)
    # Enumerate all local endpoint choices independently of variable values.
    possible = {}
    for opts in product('ar',repeat=3*m):
        endpoints = {(j//3,j%3,t) for j,t in enumerate(opts)}
        if all((X[0] in endpoints) != (X[-1] in endpoints) for X,_ in paths):
            possible[tuple(opts)] = endpoints
    truth = {}
    names = sorted({abs(x) for clause in clauses for x in clause})
    for vals in product((False,True),repeat=len(names)):
        chosen = dict(zip(names,vals))
        opts = tuple('a' if chosen[abs(x)] == (x>0) else 'r'
                     for clause in clauses*2 for x in clause)
        truth[opts] = {c for c in range(m) if 'a' in opts[3*c:3*c+3]}
    assert possible.keys() == truth.keys()
    pairs = {o:singleton_pairs(e,paths,m) for o,e in possible.items()}
    for plan in pairs.values():
        assert set(plan) == {y for y in Z if y[2]!='C'}
        assert set(plan.values()) == {x for x in P if x[2]!='U'}
        assert all(x in A[y] & B[y] for y,x in plan.items())
        assert all(max(abs(2*(q-p)-1) for p,q in zip(P[c,0,'U'],Z[c,0,'C'])) == 3
                   for c in range(m))
    sat = unsat = 0
    for flags in product((0,1),repeat=m):
        J = {c for c,present in enumerate(flags) if present}
        deleted = {(c,0,'U') for c in range(m) if c not in J}
        G = {y:(A[y] & B[y])-deleted for y in Z if y[2]!='C' or y[0] in J}
        assert matching_size(G) == len(G)-len(J)
        good = next((o for o,v in truth.items() if J <= v),None)
        if good is None:
            unsat += 1
        else:
            sat += 1
            witness(pairs[good],J,A,B)
    print(clauses, 'N', len(P), 'degrees', deg, 'feasible', sat, 'infeasible', unsat)
    return len(P)**2, sat, unsat


if __name__ == '__main__':
    assert __debug__
    count = 0
    for i,j,a,b,h in product(range(3),range(3),'ar','ar',(1,6)):
        route((0,i,a),(1,j,b),h)
        count += 1
    print(count,'ordered branch tests')
    cases = [
        [(1,1,1)],
        [(1,-1,1)],
        [(1,2,3)],
        [(1,1,1),(-1,-1,-1)],
        [(1,1,-2),(-2,1,1)],
        [(1,2,3),(-3,-1,-2)],
        [(1,-2,3),(4,5,-6)],
    ]
    print('Totals for Cartesian pairs and subsets',
          tuple(map(sum,zip(*(audit_formula(F) for F in cases)))))
