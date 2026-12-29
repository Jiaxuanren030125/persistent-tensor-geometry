"""Read a Euclidean two-distance Rips pair and check the moving-square test.

Python 3.10+, standard library. Default verification uses only the supplied
CSV.gz.  --rebuild reproduces the input via the earlier R1 sphere map.
--write explicitly regenerates the two files next to this script.
"""
from collections import Counter, deque
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import argparse
import gzip
import json

HERE = Path(__file__).resolve().parent
RAW = HERE / "rips_square.csv.gz"
REPORT = HERE / "rips_square.json"
N, Q, P = 2659, 15, 1322
B = 12 * N
A = B + 1
LATE = A + 3
HEADER = "u,v,repeat1,repeat2,constant1,constant2"
R1_DIGEST = "6ae39c6c96ba29682c2f0a4e0b8149397b0f382ef1ef5fe59306fa6dd766ff1f"
SUPPORTS = [(0, 3, 9), (0, 6, 12)]


def graph(edges):
    g = [set() for _ in range(N)]
    for u, v in edges:
        assert 0 <= u < v < N and v not in g[u]
        g[u].add(v)
        g[v].add(u)
    return g


def ground_arm(i):
    return set(range(Q + i * P, Q + (i + 1) * P))


def induced(edges, vertices):
    return {(u, v) for u, v in edges if u in vertices and v in vertices}


def rebuild():
    r1 = HERE / "rips_pair.csv.gz"
    data = gzip.decompress(r1.read_bytes())
    assert sha256(data).hexdigest() == R1_DIGEST
    edges = {tuple(map(int, t.split(b",")[:2])) for t in data.splitlines()[1:]}
    # Reuse the first map of the R1 input. Delete the unused third sphere.
    first = set(range(22, 1344))
    nbr = [set() for _ in first]
    for u, v in edges:
        if u < 22 and v in first:
            nbr[v - 22].add(u)
    raw_phi = list(map(min, nbr))
    relabel = {v: i for i, v in enumerate(sorted(set(raw_phi)))}
    assert len(relabel) == Q and relabel[0] == 0
    phi = [relabel[v] for v in raw_phi]
    assert [tuple(relabel[j] for j in t) for t in [(0, 4, 13), (0, 7, 16)]] == SUPPORTS
    target = {(relabel[u], relabel[v]) for u, v in edges if u in relabel and v in relabel}
    upper = [{i} for i in range(Q)]
    for u, v in target:
        upper[u].add(v)
    source = {(u - 22, v - 22) for u, v in edges if u in first and v in first}
    all_edges = set(target)
    blocks = []
    grades = [{}, {}]
    for i, image in enumerate((phi, [0] * P)):
        offset = Q + i * P
        arm = {(u + offset, v + offset) for u, v in source}
        all_edges.update(arm)
        for j, v in enumerate(image):
            all_edges.update((q, j + offset) for q in upper[v])
        # Two closed hemispheres, the last regular cell and its complement.
        facet = offset + P - 1
        equator = {u for u, v in arm if v == facet}
        half1 = equator | {facet}
        half2 = ground_arm(i) - {facet}
        for vertices in (equator, half1, half2):
            blocks.append(induced(arm, vertices))
        for e in arm:
            d1 = A if set(e) <= half2 else A + 1
            d2 = A if set(e) <= half1 else A + 1
            assert min(d1, d2) == A
            grades[i][e] = (d1, d2)
    parent = list(range(N))

    def find(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    tree = set()
    for block in blocks + [all_edges]:
        for u, v in sorted(block):
            a, b = find(u), find(v)
            if a != b:
                parent[a] = b
                tree.add((u, v))
    assert len(tree) == N - 1
    lines = [HEADER]
    for e in sorted(all_edges):
        vals = (B,) * 4 if e in tree else sum((g.get(e, (A + 1, A + 1)) for g in grades), ())
        lines.append(",".join(map(str, e + vals)))
    return ("\n".join(lines) + "\n").encode("ascii")


def peel(edges):
    g = graph(edges)
    leaves = deque(i for i, ngb in enumerate(g) if len(ngb) == 1)
    while leaves:
        i = leaves.popleft()
        assert len(g[i]) == 1
        j = g[i].pop()
        g[j].remove(i)
        if len(g[j]) == 1:
            leaves.append(j)
    return {i for i, ngb in enumerate(g) if ngb}


def connected(g, subset):
    start = min(subset)
    seen = {start}
    queue = deque([start])
    while queue:
        i = queue.popleft()
        for v in g[i] & subset - seen:
            seen.add(v)
            queue.append(v)
    return seen == subset


def order(g, vertices):
    def key(v):
        return v < Q, v
    lower = {v: {u for u in g[v] & vertices if key(u) < key(v)} for v in vertices}
    assert all(lower[u] <= lower[v] for v in lower for u in lower[v])
    return lower


def cliques(lower, max_dim):
    out = [[] for _ in range(max_dim + 1)]

    def visit(v, tail):
        ch = (v,) + tail
        out[len(tail)].append(ch)
        for u in sorted(lower[v]):
            visit(u, ch)

    for v in sorted(lower):
        visit(v, ())
    return out


def solve(index, higher, rhs):
    """Sparse elimination over F2 with simultaneous right hand sides."""
    pivots = {}
    for cell, val in zip(higher, rhs, strict=True):
        row = {index[x] for x in combinations(cell, len(cell) - 1)}
        while row:
            j = max(row)
            if j not in pivots:
                pivots[j] = (row, val)
                break
            terms, c = pivots[j]
            row ^= terms
            val ^= c
        else:
            assert val == 0, "inconsistent coboundary equation"
    ans = [0] * len(index)
    for j in sorted(pivots):
        row, val = pivots[j]
        for r in row:
            val ^= ans[r]
        ans[j] = val
    rank = len(pivots)
    del pivots
    for cell, val in zip(higher, rhs, strict=True):
        for face in combinations(cell, len(cell) - 1):
            val ^= ans[index[face]]
        assert val == 0, "failed independent substitution"
    return ans, rank


def ix(cells):
    return {v: i for i, v in enumerate(cells)}


def profile(cells, expected):
    sizes = list(map(len, cells))
    ranks = [0]
    for before, after in zip(cells, cells[1:]):
        _, rk = solve(ix(before), after, [0] * len(after))
        ranks.append(rk)
    ranks.append(0)
    betti = [size - x - y for size, x, y in zip(sizes, ranks, ranks[1:])]
    assert betti == expected
    return dict(counts=sizes, betti=betti, ranks=ranks[1:-1])


def inspect_map(cells, phi, nonzero):
    # For each of 16 assignments use bit 4*u+v.  The top obstruction for
    # v_3 is primitive(u_2) cup f*(v_1) in normalized simplicial cochains.
    edge, tri = ix(cells[1]), ix(cells[2])
    assign = list(product(range(4), repeat=2))
    covectors = {s: tuple(sum(1 << j for j, uv in enumerate(assign)
                              if uv[i] & (1 << bit)) for i in range(2))
                 for bit, s in enumerate(SUPPORTS)}
    ab = [covectors.get(tuple(phi[v] for v in s), (0, 0)) for s in cells[2]]
    a = [u for u, _ in ab]
    b = [v for _, v in ab]
    # Low sixteen bits are u, high sixteen bits are v.
    h1, r1 = solve(edge, cells[2], [u | v << 16 for u, v in ab])
    rhs = [(h1[edge[s[:2]]] & 0xffff) & a[tri[s[1:]]] |
           (((h1[edge[s[:2]]] & 0xffff) & b[tri[s[1:]]]) << 16) for s in cells[3]]
    h2, r2 = solve(tri, cells[3], rhs)
    mask = 0
    for s in cells[4]:
        mask ^= h2[tri[s[:3]]] & b[tri[s[2:]]]
    survives = [list(uv) for j, uv in enumerate(assign) if mask & (1 << j)]
    expected = [[1, 2], [1, 3], [3, 1], [3, 2]] if nonzero else []
    assert survives == expected and (r1, r2) == (17111, 43417)
    return {"u_v_binary_masks": survives, "d1_d2_ranks": [r1, r2],
            "image_rank": int(bool(mask))}


def verify(data):
    lines = data.decode("ascii").splitlines()
    assert lines[0] == HEADER
    rows = {}
    for line in lines[1:]:
        u, v, *values = map(int, line.split(","))
        assert (u, v) not in rows and len(values) == 4
        assert set(values) <= {A, A + 1} or values == [B] * 4
        rows[u, v] = tuple(values)
    assert max(max(abs(t[0] - t[2]), abs(t[1] - t[3])) for t in rows.values()) == 1
    assert B * B > (N - 1) * (LATE * LATE - B * B)
    tree = {e for e, v in rows.items() if v[0] == B}
    tg = graph(tree)
    assert len(tree) == N - 1 and connected(tg, set(range(N)))
    g = graph(rows)
    lower = order(g, set(range(N)))
    retract = {v: min(g[v] & set(range(Q))) if v >= Q else v for v in range(N)}
    assert all(v == r or v in lower[r] for v, r in retract.items())
    assert all(retract[u] == retract[v] or retract[u] in lower[retract[v]]
               for v in lower for u in lower[v])
    qcells = cliques(order(g, set(range(Q))), 2)
    target = profile(qcells, [1, 0, 2])
    for s in SUPPORTS:
        sphere = {v for v in range(Q) if v != 0 and (v == s[1] or s[1] in g[v])}
        # Compute connected components after deleting the common vertex.
        queue = list(sphere)
        while queue:
            v = queue.pop()
            for u in (g[v] & set(range(1, Q))) - sphere:
                queue.append(u)
                sphere.add(u)
        assert len(sphere) == 7
        triangles = [t for t in qcells[2] if set(t) <= sphere | {0}]
        assert [t for t in SUPPORTS if t in triangles] == [s]
        assert set(Counter(f for t in triangles for f in combinations(t, 2)).values()) == {2}
    samples = {}
    original = None
    for j, tag in enumerate(("repeat", "constant")):
        cores = []
        for p, q in [(A, A), (A + 1, A), (A, A + 1)]:
            active = {e for e, d in rows.items() if d[2*j] <= p and d[2*j+1] <= q}
            core = peel(active)
            assert core and core <= ground_arm(j) and connected(tg, core)
            assert active == tree | induced(rows, core)
            cores.append(core)
        eq, first, second = cores
        whole = first | second
        assert eq == first & second and whole == ground_arm(j)
        assert induced(rows, whole) == induced(rows, first) | induced(rows, second)
        assert len(first - eq) == 1 and len(second - eq) > 1
        facet = max(whole)
        assert first == {facet} | lower[facet] and second == whole - {facet}
        offset = min(whole)
        poset = {v-offset: {u-offset for u in lower[v]} for v in whole}
        if original is None:
            original = poset
        assert poset == original
        if not j:
            eq_info = profile(cliques(order(g, eq), 3), [1, 0, 0, 1])
            half1 = profile(cliques(order(g, first), 4), [1, 0, 0, 0, 0])
            half2 = profile(cliques(order(g, second), 4), [1, 0, 0, 0, 0])
            src = cliques(poset, 4)
            src_info = profile(src, [1, 0, 0, 0, 1])
            incidence = Counter(f for t in src[4] for f in combinations(t, 4))
            assert set(incidence) == set(src[3]) and set(incidence.values()) == {2}
        phi = [retract[offset + v] for v in range(P)]
        assert set(phi) == (set(range(Q)) if not j else {0})
        samples[tag] = inspect_map(src, phi, not j)
    bars = {}
    for tag, sample in samples.items():
        r = sample["image_rank"]
        bars[tag] = [[A, LATE - 1, r], [A + 1, LATE - 1, 15 - r]]
    return {"raw_sha256": sha256(data).hexdigest(), "vertices": N, "listed_edges": len(rows),
            "unlisted_distance": LATE, "diagonal": 0, "target_vertices": [0, Q-1],
            "tree": B, "core_start": A, "common_top_start": A+1, "simplex": LATE,
            "gram_margin": B*B-(N-1)*(LATE*LATE-B*B), "pair_distortion": 1,
            "distance_histogram": {",".join(map(str, t)): n for t, n in sorted(Counter(rows.values()).items())},
            "target": target, "target_cocycles": SUPPORTS, "equator": eq_info, "first_half": half1,
            "second_half": half2, "union": src_info, "maps": samples, "bars": bars}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--rebuild", action="store_true")
    opts = parser.parse_args()
    data = rebuild() if opts.write else gzip.decompress(RAW.read_bytes())
    if opts.rebuild:
        assert rebuild() == data
    rep = json.dumps(verify(data), sort_keys=True, indent=2) + "\n"
    if opts.write:
        RAW.write_bytes(gzip.compress(data, mtime=0))
        REPORT.write_text(rep, encoding="utf-8")
    else:
        assert rep == REPORT.read_text(encoding="utf-8")
    print(rep, end="")


if __name__ == "__main__":
    main()

