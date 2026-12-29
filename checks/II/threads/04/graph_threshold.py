"""Exact bijective distortion for connected graphs, using the separator DP of §3.1.

Intended for small verification cases. The full image and one witness per
signature are kept explicitly. All graph vertices are indices in range(n).
"""
from itertools import permutations
from tree_match import metric, distortion


def layering(G, depth):
    """The rooted cluster tree, its clusters and bags, in bottom-up order."""
    clusters, children, prev = [], [], []
    for d in range(max(depth),-1,-1):
        unseen = {i for i,h in enumerate(depth) if h >= d}
        owner = {}
        current = []
        while unseen:
            nodes = [unseen.pop()]
            for v in nodes:
                owner[v] = len(clusters)
                for w in G[v]:
                    if w in unseen:
                        unseen.remove(w)
                        nodes.append(w)
            current.append(len(clusters))
            clusters.append(tuple(sorted(i for i in nodes if depth[i] == d)))
            children.append([])
        for i in prev:
            children[owner[clusters[i][0]]].append(i)
        prev = current
    bags = clusters.copy()
    for i, kids in enumerate(children):
        for j in kids:
            bags[j] = clusters[i] + clusters[j]
    return clusters, children, bags


def graph_threshold(G, H, D):
    """Return a bijection of distortion at most D, or None."""
    n = len(G)
    assert n == len(H) >= 1 and D == int(D) >= 0
    D = int(D)
    if D >= n-1:
        return list(range(n))
    A, B = metric(G), metric(H)
    assert min(map(min,A)) == min(map(min,B)) == 0
    clusters, children, bags = layering(G, A[0])
    lam = max(A[u][v] for bag in bags for u in bag for v in bag)
    R = lam + 2*D
    near = [tuple(i for i,a in enumerate(row) if a <= lam+D) for row in B]
    guard = max(map(len,near))
    if max(map(len,bags)) > guard:
        return None

    def ports(I, phi):
        P = set(phi)
        P.update(w for w in I if any(y not in I for y in H[w]))
        if any(B[w][v] > R for v in phi for w in P):
            return None
        return tuple(sorted(P))

    def bag_maps(bag):
        for v in range(n):
            for tail in permutations([w for w in near[v] if w != v], len(bag)-1):
                phi = (v,) + tail
                if all(abs(A[a][b] - B[phi[i]][phi[j]]) <= D
                       for i,a in enumerate(bag) for j,b in enumerate(bag[:i])):
                    yield phi

    def forget(old_bag, new_bag, states):
        # In this layering, the retained cluster is the prefix of the child bag.
        k = len(new_bag)
        assert old_bag[:k] == new_bag
        out = {}
        for (phi,I,sigs),(P,witness) in states.items():
            new = phi[:k]
            W = ports(I,new)
            if W is None:
                continue
            inds = [P.index(b) for b in W]
            S = {tuple(tuple(row[i] for i in inds) for row in m[:k]) for m in sigs}
            for x,y in zip(old_bag[k:],phi[k:]):
                S.add(tuple(tuple(A[x][a]-B[y][b] for b in W) for a in new_bag))
            out[new,I,frozenset(S)] = W,witness
        return out

    def introduce(old_bag, new_bag, states, candidates):
        k = len(old_bag)
        assert old_bag == new_bag[-k:]
        out = {}
        for new in candidates:
            for (phi,I,sigs),(P,witness) in states.items():
                if phi != new[-k:] or not I.isdisjoint(new[:-k]):
                    continue
                J = I.union(new)
                W = ports(J,new)
                if W is None:
                    continue
                S = set()
                for m in sigs:
                    def diff(a,b):
                        return min(A[c][a] + max(m[i][j]-B[h][b] for j,h in enumerate(P))
                                   for i,c in enumerate(old_bag))
                    M = tuple(tuple(diff(a,b) for b in W) for a in new_bag)
                    if any(abs(M[i][W.index(y)]) > D for i,y in enumerate(new)):
                        break
                    S.add(M)
                else:
                    out[new,J,frozenset(S)] = W, {**witness, **dict(zip(new_bag,new))}
        return out

    def join(left,right):
        out = {}
        for (phi,I,sigs),(P,f) in left.items():
            for (psi,J,types),(Q,g) in right.items():
                if phi != psi or len(I & J) != len(phi):
                    continue
                K = I | J
                W = ports(K,phi)
                if W is None:
                    continue
                def cross(m,l):
                    return min(max(a[i]+b[j]-B[h][k] for i,h in enumerate(P)
                                   for j,k in enumerate(Q)) for a,b in zip(m,l))
                if any(abs(cross(m,l)) > D for m in sigs for l in types):
                    continue
                S = set()
                for boundary, signatures in ((P,sigs),(Q,types)):
                    for m in signatures:
                        S.add(tuple(tuple(max(row[j]-B[h][w] for j,h in enumerate(boundary))
                                          for w in W) for row in m))
                out[phi,K,frozenset(S)] = W,{**f,**g}
        return out

    tables = {}
    for i,bag in enumerate(bags):
        options = list(bag_maps(bag))
        table = {(phi,frozenset(phi),frozenset()):(tuple(sorted(phi)),dict(zip(bag,phi)))
                 for phi in options}
        for j in children[i]:
            smaller = forget(bags[j],clusters[i],tables.pop(j))
            enlarged = introduce(clusters[i],bag,smaller,options)
            table = join(table,enlarged)
            if not table:
                return None
        tables[i] = table
    if not table:
        return None
    _, witness = next(iter(table.values()))
    result = [witness[i] for i in range(n)]
    assert distortion(A,B,result) <= D
    return result
