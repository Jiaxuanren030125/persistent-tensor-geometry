"""Exact tree-to-graph maximum-distortion threshold test. See RESULT.md, §3.1."""
from itertools import product
from tree_match import rooted, metric, distortion


def tree_threshold(T, G, D):
    """T is a unit tree and G a connected unit graph. Return a permutation or None."""
    n = len(T)
    assert len(G) == n >= 1 and int(D) == D >= 0
    assert sum(map(len,T)) == 2*(n-1)
    dist = metric(G)
    assert all(min(row) == 0 for row in dist)
    if D >= n-1:
        return list(range(n))
    D = int(D)
    order, _, parent = rooted(T,0)
    near = [[i for i in range(n) if 0 < row[i] <= D+1] for row in dist]
    if max(map(len,T)) > max(map(len,near)):
        return None
    tables = {}

    def cross(A, B):
        _, a, signatures, _ = A
        _, b, profiles, _ = B
        for r in signatures:
            for s in profiles:
                val = 2 + max(r[i]+s[j]-dist[u][v]
                              for i,u in enumerate(a) for j,v in enumerate(b))
                if abs(val) > D:
                    return False
        return True

    def lift(a, r, w):
        return 1 + max(r[i] - dist[b][w] for i,b in enumerate(a))

    for u in reversed(order):
        children = [a for a in T[u] if parent[a] == u]
        tables[u] = [{} for _ in range(n)]
        for v in range(n):
            if len(near[v]) < len(T[u]):
                continue
            choices = []
            for a in children:
                options = []
                for w in near[v]:
                    for rec in tables[a][w].values():
                        I, boundary, signatures, _ = rec
                        if v not in I and all(abs(lift(boundary,r,v)) <= D for r in signatures):
                            options.append(rec)
                choices.append(options)
            for parts in product(*choices):
                I = frozenset({v}).union(*(part[0] for part in parts))
                if len(I) != 1 + sum(len(part[0]) for part in parts):
                    continue
                boundary = tuple(sorted(w for w in I if any(z not in I for z in G[w])))
                if any(dist[v][w] > 2*D for w in boundary):
                    continue
                if any(not cross(A,B) for i,A in enumerate(parts) for B in parts[:i]):
                    continue
                sig = {tuple(-dist[v][w] for w in boundary)}
                for _, old_boundary, old_sig, _ in parts:
                    for r in old_sig:
                        sig.add(tuple(lift(old_boundary,r,w) for w in boundary))
                assert all(abs(x) <= 3*D for r in sig for x in r)
                key = (I,frozenset(sig))
                if key not in tables[u][v]:
                    witness = {u:v}
                    for part in parts:
                        witness.update(part[3])
                    tables[u][v][key] = (I, boundary, sig, witness)
                    if u == 0:
                        result = [witness[i] for i in range(n)]
                        assert distortion(metric(T),dist,result) <= D
                        return result
        for a in children:
            del tables[a]
    return None
