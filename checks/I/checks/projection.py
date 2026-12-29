"""Finite audit for notes/SAC2-projection.md. Only Python 3.10+ stdlib is used.

Run this script to verify the committed JSON. Option --write recreates that snapshot.
No finite test establishes the continuous sheaf assertions.
"""
from __future__ import annotations

from collections import Counter
from itertools import permutations, product
from functools import lru_cache
from pathlib import Path
import argparse
import json


def require(ok, *details):
    if not ok:
        raise AssertionError(details)


def rank(rows, p):
    basis = {}
    for v in rows:
        row = {k: x % p for k, x in v.items() if x % p}
        while row:
            i = min(row)
            a = row[i]
            if i not in basis:
                inv = pow(a, -1, p)
                basis[i] = {j: (b*inv) % p for j, b in row.items()}
                break
            for j, b in basis[i].items():
                c = (row.get(j, 0)-a*b) % p
                if c:
                    row[j] = c
                else:
                    row.pop(j, None)
    return len(basis)


def zigzag(order, lam):
    """Construct the full cellular sheaf diagram for a PL height on a circle.

    Even strata are levels, odd strata are the intervening open intervals.
    Subdivide every edge at each intermediate level. Put one holonomy weight
    on the very first incidence of the resulting cyclic graph.
    """
    vertices = []
    for a, b in zip(order, order[1:]+order[:1]):
        vertices.extend(range(2*a, 2*b, 1 if b > a else -1))
    nodes = [[] for _ in range(2*len(order)-1)]
    for i, s in enumerate(vertices):
        nodes[s].append(i)
    edges = {}
    for i, a in enumerate(vertices):
        j = (i+1) % len(vertices)
        b = vertices[j]
        require(abs(a-b) == 1)
        u, v = (i, j) if a % 2 == 0 else (j, i)
        w = lam if i == 0 else 1
        edges.setdefault((vertices[u], vertices[v]), {}).setdefault(u, {})[v] = w
    return nodes, edges


def generalized_rank(zz, lo, hi, p):
    nodes, edges = zz
    equations, relations = [], []
    for i in range(lo, hi+1):
        if i % 2:
            continue
        for j in (i-1, i+1):
            if not lo <= j <= hi:
                continue
            cols = edges.get((i, j), {})
            constraint = {y: {y: 1} for y in nodes[j]}
            for x in nodes[i]:
                col = cols.get(x, {})
                relations.append({x: 1, **{y: -a for y, a in col.items()}})
                for y, a in col.items():
                    constraint[y][x] = -a
            equations.extend(constraint.values())
    # If D describes the limit by equations, Q describes the colimit by its
    # relation columns, then rank(lim->colim) = rank([[D,0],[P,Q]])-rankD-rankQ,
    # where P projects to the first node. Assemble this matrix by columns.
    columns = {}
    for i, row in enumerate(equations):
        for j, a in row.items():
            columns.setdefault(j, {})[-i-1] = a
    for j in nodes[lo]:
        columns.setdefault(j, {})[j] = 1
    return rank(list(columns.values())+relations, p)-rank(equations, p)-rank(relations, p)


def zigzag_check(max_size=6):
    profiles = {}
    for n in range(3, max_size+1):
        pairs = 0
        controls = 0
        cases = 0
        for tail in permutations(range(1, n)):
            order = (0,)+tail
            zz = [zigzag(order, l) for l in (1, 2, 3)]
            cases += 1
            for lo in range(2*n-1):
                for hi in range(lo, 2*n-1):
                    triv, a, b = (generalized_rank(z, lo, hi, 5) for z in zz)
                    require(a == b, 'mismatch', order, lo, hi, a, b)
                    if lo == 0 and hi == 2*n-2:
                        require(triv == 1 and a == 0)
                        controls += 1
                    else:
                        require(triv == a, 'proper interval has holonomy', order, lo, hi)
                    pairs += 1
        profiles[str(n)] = dict(anchored_cyclic_height_orders=cases,
                                contiguous_subzigzags=pairs,
                                different_full_interval_for_trivial_system=controls)
    return profiles


def ident(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def sub(a, b, p):
    return tuple(tuple((x-y) % p for x, y in zip(r, s)) for r, s in zip(a, b))


def mm(a, b, p):
    return tuple(tuple(sum(x*y for x, y in zip(r, col)) % p for col in zip(*b)) for r in a)


def dense_rank(a, p):
    return rank((dict(enumerate(r)) for r in a), p)


def mats(n, m, p):
    for row in product(range(p), repeat=n*m):
        yield tuple(tuple(row[i*m:i*m+m]) for i in range(n))


@lru_cache(None)
def intertwiners(a, b, p):
    return tuple(h for h in mats(len(b), len(a), p) if mm(h, a, p) == mm(b, h, p))


def inverse(a, p):
    n = len(a)
    rows = [list(u+v) for u, v in zip(a, ident(n))]
    for j in range(n):
        i = next(i for i in range(j, n) if rows[i][j])
        rows[i], rows[j] = rows[j], rows[i]
        c = pow(rows[j][j], -1, p)
        rows[j] = [(x*c) % p for x in rows[j]]
        for i in range(n):
            if i != j:
                c = rows[i][j]
                rows[i] = [(x-c*y) % p for x, y in zip(rows[i], rows[j])]
    result = tuple(tuple(u[n:]) for u in rows)
    require(mm(a, result, p) == ident(n))
    return result


def conjugacy_reps(n, p):
    group = {t: inverse(t, p) for t in mats(n, n, p) if dense_rank(t, p) == n}
    reps, seen = [], set()
    for a in group:
        if a not in seen:
            reps.append(a)
            seen.update(mm(mm(t, a, p), inv, p) for t, inv in group.items())
    require(seen == group.keys())
    return reps, len(group)


def jordan_profile(a, p, length):
    n = len(a)
    d, power = sub(a, ident(n), p), ident(n)
    dims = []
    for _ in range(length):
        power = mm(d, power, p)
        dims.append(n-dense_rank(power, p))
    return tuple(dims)


@lru_cache(None)
def action_on_kernel_and_coker(a, composite, p):
    n = len(a)
    d = sub(a, ident(n), p)
    diff = sub(composite, ident(n), p)
    # Identity on ker d iff row space of the difference is in row space of d.
    # Identity on coker d iff each column is in im d.
    r = dense_rank(d, p)
    on_ker = dense_rank(d+diff, p) == r
    on_coker = dense_rank(tuple(tuple(r)+tuple(s) for r, s in zip(d, diff)), p) == r
    return on_ker, on_coker


def compare_composites(a, b, p, length):
    ja, jb = (jordan_profile(t, p, length) for t in (a, b))
    same = a == b   # representatives were selected using invertible intertwiners
    same_primary = ja == jb
    same_h = ja[0] == jb[0]
    small, large, intermediate = False, False, False
    for f in intertwiners(a, b, p):
        for g in intertwiners(b, a, p):
            gf, fg = mm(g, f, p), mm(f, g, p)
            small |= gf == ident(len(a)) and fg == ident(len(b))
            ka, ca = action_on_kernel_and_coker(a, gf, p)
            kb, cb = action_on_kernel_and_coker(b, fg, p)
            intermediate |= ca and cb
            large |= ka and ca and kb and cb
            if small and intermediate and large:
                break
        if small and intermediate and large:
            break
    require(small == same, 'conjugacy', a, b)
    require(large == same_primary, 'kernel and cokernel', a, b)
    require(intermediate == same_primary, 'only cokernel', a, b)
    return 'infinite' if not same_h else ('0' if same else ('R' if same_primary else '2R'))


def scalar_modules(a, p):
    """Check (9) including the degree-one bar using regraded presentation ranks."""
    n = len(a)
    h = n-dense_rank(sub(a, ident(n), p), p)
    columns = []
    for t in (ident(n), a):
        for i in range(n):
            columns.append({j: t[j][i] for j in range(n)} | {n+i: -1})
    cases = 0
    for b1, b2, d1, d2, e in product(range(3), repeat=5):
        u, v = sorted((b1, b2))
        w, z = sorted((d1, d2))
        if v > w or z > e:
            continue
        # Compare time 0 to time 1. Codes 0,1,2 stand for <=0, (0,1], >1.
        src = [{i: 1} for i in range(2*n) if (b1, b2)[i//n] == 0]
        rel = [col for i, col in enumerate(columns) if (d1, d2)[i//n] <= 1]
        rk = rank(rel+src, p)-rank(rel, p)
        need = n*int(v == 0 and w > 1)+(n-h)*int(u == 0 and z > 1)+h*int(u == 0)
        require(rk == need, 'H0', a, rk, need)
        first = [col for i, col in enumerate(columns) if (d1, d2)[i//n] == 0]
        r1 = len(first)-rank(first, p) if e > 1 else 0
        require(r1 == h*int(z == 0 and e > 1), 'H1', a)
        cases += 1
    return cases


def matrix_check():
    out = {}
    for p, max_n in ((2, 3), (3, 2), (5, 2)):
        reps, sizes = [], []
        for n in range(1, max_n+1):
            sample, gl = conjugacy_reps(n, p)
            reps.extend(sample)
            sizes.append([n, gl, len(sample)])
        cases = sum(scalar_modules(a, p) for a in reps)
        counts = Counter(compare_composites(a, b, p, max_n) for a, b in product(reps, repeat=2))
        out[str(p)] = {'dimension_GL_order_conjugacy_classes': sizes,
                       'ordered_representative_pairs': len(reps)**2,
                       'predicted_distances_after_composition_checks': dict(sorted(counts.items())),
                       'two_threshold_signatures_tested_for_formula_9': cases}
        intertwiners.cache_clear()
        action_on_kernel_and_coker.cache_clear()
    return out


def graph_model(heights, links, weights):
    """Subdivide a graph at every other vertex height, with intermediate level nodes."""
    dim = len(weights[0])
    position = [2*h for h in heights]
    transport = {}
    for (a, b), w in zip(links, weights):
        s, t = position[a], position[b]
        step = 1 if t > s else -1
        path = [a]
        for value in range(s+step, t, step):
            path.append(len(position))
            position.append(value)
        path.append(b)
        for j, (u, v) in enumerate(zip(path, path[1:])):
            if position[u] % 2:
                u, v = v, u
            # The initial half edge goes from a point stalk to an edge stalk.
            transport[u, v] = w if j == 0 else ident(dim)
    nodes = [[] for _ in range(2*len(heights)-1)]
    edges = {}
    for k, s in enumerate(position):
        nodes[s].extend(dim*k+j for j in range(dim))
    for (u, v), w in transport.items():
        cols = edges.setdefault((position[u], position[v]), {})
        for i in range(dim):
            col = cols.setdefault(dim*u+i, {})
            for j in range(dim):
                if w[j][i]:
                    col[dim*v+j] = w[j][i]
    return (nodes, edges), (position, transport, dim)


def subgraph_sections(graph, lo, hi, p):
    """Use undirected components and solve for parallel vectors on each spanning one."""
    position, transport, dim = graph
    adj = {u: [] for u, t in enumerate(position) if lo <= t <= hi}
    for u, v in transport:
        if u in adj and v in adj:
            adj[u].append(v)
            adj[v].append(u)
    remaining, answer = set(adj), 0
    while remaining:
        todo, block = [next(iter(remaining))], set()
        while todo:
            u = todo.pop()
            if u not in block:
                block.add(u)
                todo.extend(adj[u])
        remaining -= block
        if not {lo, hi}.issubset({position[u] for u in block}):
            continue
        eqns = []
        for (u, v), w in transport.items():
            if u in block and v in block:
                for j in range(dim):
                    eqns.append({dim*v+j: -1} | {dim*u+i: x for i, x in enumerate(w[j])})
        answer += dim*len(block)-rank(eqns, p)
    return answer


def null_basis(rows, coordinates, p):
    """Kernel vectors in the ambient coordinates, with free variables set in turn."""
    basis = {}
    for v in rows:
        row = {k: x % p for k, x in v.items() if x % p}
        while row:
            i = min(row)
            a = row[i]
            if i not in basis:
                inv = pow(a, -1, p)
                basis[i] = {j: (b*inv) % p for j, b in row.items()}
                break
            for j, b in basis[i].items():
                c = (row.get(j, 0)-a*b) % p
                if c:
                    row[j] = c
                else:
                    row.pop(j, None)
    result = {}
    for j in set(coordinates)-set(basis):
        v = {j: 1}
        for i in sorted(basis, reverse=True):
            v[i] = -sum(t*v.get(k, 0) for k, t in basis[i].items()) % p
        require(not any(sum(x*v.get(k, 0) for k, x in eq.items()) % p for eq in rows))
        result[j] = v
    return result


def plateau_check(heights, links, weights, p):
    """Include equal-height edges, restricting each point stalk to its parallel vectors."""
    levels = sorted(set(heights))
    index = [levels.index(x) for x in heights]
    moving, moving_weights, flat = [], [], {}
    for (u, v), w in zip(links, weights):
        if heights[u] == heights[v]:
            flat[u, v] = w
        else:
            moving.append((u, v))
            moving_weights.append(w)
    nlevels = 2*len(levels)-1
    if not moving:
        # Keep all vertices as a single fiber. There are no open stratum arrows.
        d = len(weights[0])
        nodes, edges = [list(range(d*len(heights)))], {}
        position, transport = [0]*len(heights), {}
    else:
        (nodes, edges), (position, transport, d) = graph_model(index, moving, moving_weights)
        nodes = nodes[:nlevels]
    transport.update(flat)
    graph = position, transport, d
    for s in range(0, nlevels, 2):
        rows = []
        for (u, v), w in flat.items():
            if position[u] == s:
                for j in range(d):
                    rows.append({d*v+j: -1} | {d*u+i: x for i, x in enumerate(w[j])})
        basis = null_basis(rows, nodes[s], p)
        nodes[s] = list(basis)
        for j in (s-1, s+1):
            if not 0 <= j < nlevels:
                continue
            old = edges.get((s, j), {})
            new = {}
            for idx, vector in basis.items():
                out = {}
                for a, c in vector.items():
                    for b, w in old.get(a, {}).items():
                        out[b] = (out.get(b, 0)+w*c) % p
                new[idx] = out
            edges[s, j] = new
    count = 0
    for lo in range(nlevels):
        for hi in range(lo, nlevels):
            left = generalized_rank((nodes, edges), lo, hi, p)
            right = subgraph_sections(graph, lo, hi, p)
            require(left == right, 'flat edges', heights, lo, hi, left, right)
            count += 1
    return count


def graph_check():
    graphs = {
        'K4': (4, ((0,1), (0,2), (0,3), (1,2), (1,3), (2,3))),
        'theta_and_leaf': (5, ((0,1), (1,3), (0,2), (2,3), (0,3), (3,4)))
    }
    weights = [
        [ident(2)]*6,
        [((1, j % 5), (0, 1)) for j in range(6)],
        [ident(2), ((1, 2), (0, 1)), ((1, 0), (3, 1)),
         ((0, 1), (1, 0)), ((2, 1), (1, 2)), ((3, 1), (0, 4))],
    ]
    for w in weights:
        require(all(dense_rank(t, 5) == 2 for t in w))
    counts = {}
    for name, (n, links) in graphs.items():
        cases = 0
        for heights in permutations(range(n)):
            if n == 5 and heights.index(0) != 0:
                continue
            for w in weights:
                zz, graph = graph_model(heights, links, w)
                for lo in range(2*n-1):
                    for hi in range(lo, 2*n-1):
                        left = generalized_rank(zz, lo, hi, 5)
                        right = subgraph_sections(graph, lo, hi, 5)
                        require(left == right, name, heights, lo, hi, left, right)
                        cases += 1
        counts[name] = cases
        counts[name+'_heights_0_1_2_allowing_flat_edges'] = sum(
            plateau_check(heights, links, w, 5)
            for heights in product(range(3), repeat=n) for w in weights)
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    options = parser.parse_args()
    out = {'scope': 'Finite linear algebra and PL checks only. No sheaf or continuum verification.',
           'cyclic_graphs_F5_holonomies_1_2_3': zigzag_check(),
           'rank_two_subgraph_tests_over_F5_for_formula_11': graph_check(),
           'matrix_tests_by_prime': matrix_check()}
    path = Path(__file__).with_suffix('.json')
    if options.write:
        path.write_text(json.dumps(out, indent=2, sort_keys=True)+'\n', encoding='utf8')
    else:
        require(json.loads(path.read_text(encoding='utf8')) == out)
    print('PASS', path.name)


if __name__ == '__main__':
    main()
