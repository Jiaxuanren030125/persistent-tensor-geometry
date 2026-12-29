"""A constructive approximation to the minimum additive distortion of a tree bijection.

The two inputs are adjacency lists on range(n) for simple undirected unit trees.
Only the Python standard library is needed. For the proof and conventions see RESULT.md.
"""
from collections import deque
from math import isqrt


def rooted(graph, root):
    n = len(graph)
    depth, parent = [-1] * n, [-1] * n
    order = [root]
    depth[root] = 0
    for u in order:
        for v in graph[u]:
            if depth[v] < 0:
                parent[v] = u
                depth[v] = depth[u] + 1
                order.append(v)
    assert len(order) == n
    return order, depth, parent


def metric(graph):
    return [rooted(graph, u)[1] for u in range(len(graph))]


def distortion(dx, dy, perm):
    assert sorted(perm) == list(range(len(dx)))
    return max(abs(dx[i][j] - dy[u][v])
               for i, u in enumerate(perm) for j, v in enumerate(perm))


def significant(root_data, trim):
    order, depth, parent = root_data
    height = [0] * len(order)
    long_children = [0] * len(order)
    for v in reversed(order[1:]):
        u = parent[v]
        height[u] = max(height[u], height[v] + 1)
        long_children[u] += int(height[v] >= trim)
    return [depth[v] for v in order if long_children[v] >= 2]


def safe_levels(x, y, delay, trim):
    bad = set()
    marks = significant(x, trim) + significant(y, trim)
    for b in marks:
        bad.update(range(b + 1, b + 1 + 3 * delay // 2))
    cuts = []
    d = delay
    while d <= max(max(x[1]), max(y[1])):
        if d in bad:
            d += 1
        else:
            cuts.append(d)
            d += delay
    return cuts, delay + len(bad)


class Skeleton:
    """-1 denotes the artificial root. Other node IDs are vertices of the input."""
    def __init__(self, data, cuts, delay, trim):
        order, depth, parent = data
        self.nodes = {-1: order}
        self.required = {-1: len(order)}
        self.children = {-1: []}
        self.depth = {-1: 0}
        last = [-1] * len(order)
        for d in cuts:
            ancestor = [-1] * len(order)
            regions = {}
            for v in order:
                if depth[v] < d:
                    continue
                ancestor[v] = v if depth[v] == d else ancestor[parent[v]]
                if depth[v] >= d + trim:
                    regions.setdefault(ancestor[v], []).append(v)
            for u, region in regions.items():
                self.children[last[u]].append(u)
                self.children[u] = []
                self.nodes[u] = region
                self.depth[u] = d
                self.required[u] = sum(depth[v] >= d + trim + delay for v in region)
            # last[u] is the previous cut ancestor, including for shallow u.
            last = ancestor


def perfect_matching(edges):
    """Bipartite augmenting paths on a square graph. Returns the left mates or None."""
    n = len(edges)
    mate, owner = [-1] * n, [-1] * n
    for start in range(n):
        via = [-1] * n
        todo = deque([start])
        end = -1
        while todo and end == -1:
            i = todo.popleft()
            for j in edges[i]:
                if via[j] != -1:
                    continue
                via[j] = i
                if owner[j] == -1:
                    end = j
                    break
                todo.append(owner[j])
        if end < 0:
            return None
        while end != -1:
            i = via[end]
            mate[i], owner[end], end = end, i, mate[i]
    return mate


def children_matching(X, u, Y, v, table):
    A, B = X.children[u], Y.children[v]
    a, b = len(A), len(B)
    # Dummy copies of the opposite side can absorb optional children.
    edges = []
    for x in A:
        edges.append([j for j, y in enumerate(B) if (x, y) in table])
        if X.required[x] == 0:
            edges[-1].extend(range(b, b + a))
    extras = [j for j, y in enumerate(B) if Y.required[y] == 0] + list(range(b, b + a))
    edges.extend([extras] * b)
    mates = perfect_matching(edges)
    if mates is None:
        return None
    return [(x, B[j]) for x, j in zip(A, mates) if j < b]


def align(X, Y):
    table = {}
    for u in reversed(X.nodes):
        for v in Y.nodes:
            if X.depth[u] != Y.depth[v]:
                continue
            count = min(len(X.nodes[u]), len(Y.nodes[v]))
            if count < max(X.required[u], Y.required[v]):
                continue
            children = children_matching(X, u, Y, v, table)
            if children is not None:
                table[u, v] = (count, children)
    if (-1, -1) not in table:
        return None
    chosen = [(-1, -1)]
    for pair in chosen:
        chosen.extend(table[pair][1])
    n = len(X.nodes[-1])
    perm, targets = [-1] * n, set()
    for u, v in reversed(chosen):
        q, children = table[u, v]
        # Nodes in each region are in nondecreasing depth order.
        # The last q include all forced vertices and all selected descendants.
        left = [i for i in X.nodes[u][-q:] if perm[i] < 0]
        right = [j for j in Y.nodes[v][-q:] if j not in targets]
        assert len(left) == len(right) == q - sum(table[p][0] for p in children)
        for i, j in zip(left, right):
            perm[i] = j
            targets.add(j)
    assert sorted(perm) == list(range(n))
    return perm


def try_delay(x, y, delay, trim):
    cuts, gap = safe_levels(x, y, delay, trim)
    perm = align(Skeleton(x, cuts, delay, trim), Skeleton(y, cuts, delay, trim))
    return perm, 4 * (gap + trim + delay)


def exact_isomorphism(x, y):
    """Bottom-up rooted tree signatures, with a common dictionary."""
    names = {}
    def signature(data):
        order, _, par = data
        kids = [[] for _ in order]
        labels = [None] * len(order)
        for v in reversed(order):
            kids[v].sort(key=labels.__getitem__)
            sig = tuple(labels[u] for u in kids[v])
            labels[v] = names.setdefault(sig, len(names))
            if par[v] != -1:
                kids[par[v]].append(v)
        return labels[order[0]], kids
    hx, a = signature(x)
    hy, b = signature(y)
    if hx != hy:
        return None
    perm = [-1] * len(x[0])
    todo = [(x[0][0], y[0][0])]
    for u, v in todo:
        perm[u] = v
        todo.extend(zip(a[u], b[v]))
    return perm


def approximate_tree_bijection(G, H):
    """Returns (actual distortion, bijection, first successful positive guess or 0)."""
    n = len(G)
    assert len(H) == n >= 1
    for graph in (G, H):
        assert sum(map(len, graph)) == 2 * (n - 1)
        assert all(i not in row and len(row) == len(set(row)) and
                   all(i in graph[j] and 0 <= j < n for j in row)
                   for i, row in enumerate(graph))
    x = rooted(G, 0)
    ys = [rooted(H, v) for v in range(n)]
    for y in ys:
        perm = exact_isomorphism(x, y)
        if perm is not None:
            return 0, perm, 0
    dx, dy = metric(G), [y[1] for y in ys]
    for D in range(1, n):
        best = None
        for y in ys:
            # An additional cheap necessary test for this choice of roots.
            if any(abs(i - j) > D for i, j in zip(sorted(x[1]), sorted(y[1]))):
                continue
            # The last trim is the one used in the worst-case existence proof.
            # Smaller trims are optional and often improve the returned matching.
            bound = isqrt(3 * n * D - 1) + 1
            for t in sorted({0, D, bound}):
                perm, cap = try_delay(x, y, D, t)
                if perm is None:
                    continue
                cost = distortion(dx, dy, perm)
                assert cost <= cap
                if cost <= 8 * (bound + D):
                    best = min(best, (cost, perm)) if best else (cost, perm)
        if best is not None:
            return best[0], best[1], D
    raise AssertionError("no admissible guess")
