"""Shared centre model for one group with two time slots. Based on audits/metric-tda/verify_flag.py.
--full uses n=128. Without this switch n=4 tests cellular algebra only."""
from collections import Counter
from itertools import combinations, permutations
import json
import sys


def rank_f2(columns):
    pivots = {}
    for x in columns:
        while x:
            idx = x.bit_length()-1
            if idx not in pivots:
                pivots[idx] = x
                break
            x ^= pivots[idx]
    return len(pivots)


def canonical(*v):
    assert len(set(v))==len(v)
    return tuple(sorted(v))


def edge_set(T):
    return {e for t in T for e in combinations(t,2)}


def betti(T):
    V = sorted({v for t in T for v in t})
    E = sorted(edge_set(T))
    vi = {v:i for i,v in enumerate(V)}
    ei = {e:i for i,e in enumerate(E)}
    rank1 = rank_f2((1<<vi[i]) ^ (1<<vi[j]) for i,j in E)
    rank2 = rank_f2(sum(1<<ei[e] for e in combinations(t,2)) for t in T)
    return [len(V)-rank1,len(E)-rank1-rank2,len(T)-rank2]


def compressed_betti(triangles):
    """Exact F2 Betti via triangle incidences, no dense boundary matrix.

    Each degree-two edge forces equal coefficients in a 2-cycle. Eliminate
    those constraints first, then row reduce the remaining parity checks.
    Every vertex and edge in this instance is contained in a triangle.
    """
    def root(a,i):
        while a[i]!=i:
            a[i]=a[a[i]]
            i=a[i]
        return i
    def join(a,i,j):
        i,j = root(a,i),root(a,j)
        if i!=j:
            a[max(i,j)] = min(i,j)
    components = list(range(len(triangles)))
    vertices = {}
    incidence = {}
    for idx,t in enumerate(triangles):
        for v in t:
            vertices.setdefault(v,v)
        for e in combinations(t,2):
            incidence.setdefault(e,[]).append(idx)
    residual = []
    for (v,w),rows in incidence.items():
        join(vertices,v,w)
        if len(rows)==2:
            join(components,*rows)
        else:
            residual.append(rows)
    labels = {i:k for k,i in enumerate(j for j,z in enumerate(components) if j==z)}
    constraints = []
    for rows in residual:
        val = 0
        for j in rows:
            val ^= 1<<labels[root(components,j)]
        constraints.append(val)
    b2 = len(labels)-rank_f2(constraints)
    b0 = sum(i==v for i,v in vertices.items())
    b1 = b0+b2-(len(vertices)-len(incidence)+len(triangles))
    return [b0,b1,b2]


def normalized_rank(edges,cochains):
    """Test cocycle independence modulo coboundaries via a spanning tree."""
    adjacency = {}
    for u,v in edges:
        adjacency.setdefault(u,[]).append(v)
        adjacency.setdefault(v,[]).append(u)
    p,stack = {0:0},[0]
    while stack:
        i = stack.pop()
        for j in adjacency[i]:
            if j not in p:
                p[j] = p[i]^cochains[canonical(i,j)]
                stack.append(j)
    assert len(p)==len(adjacency)
    return rank_f2(p[i]^p[j]^cochains[i,j] for i,j in edges)


def build(full=False):
    n = 128 if full else 4
    graphs = [[(i,i+1) for i in range(n-1)],[(0,i) for i in range(1,n)]]

    v_labels, h_labels = {}, {}
    all_triangles, cochain, surfaces, marker_edges, desired = set(), {}, [], [], []
    def vertex(*args):
        return v_labels.setdefault(args,len(v_labels))
    def generator(*args):
        return h_labels.setdefault(args,len(h_labels))
    def loop(g,sign):
        a,b = vertex("axis",g,0), vertex("axis",g,1)
        return [vertex("base"),a,b] if sign==1 else [vertex("base"),b,a]
    def triangle(a,b,c):
        sub.add(canonical(a,b,c))
        for i,j in combinations((a,b,c),2):
            e = canonical(i,j)
            value = potentials[i]^potentials[j]
            old = cochain.setdefault(e,value)
            assert old==value
    def put_boundary(k,idx):
        return vertex("ring",slot,edge,k,idx)
    for slot,graph in enumerate(graphs):
        z = generator("shared_z",slot//2)
        center = vertex("slot",slot,"center")
        u = vertex("slot",slot,"u")
        v = vertex("slot",slot,"v")
        marker_edges.append(canonical(center,u))
        for edge,(i,j) in enumerate(graph):
            a,b,c = generator("a",slot if i else -1,i),generator("a",slot if j else -1,j),generator("c",slot,edge)
            extra = 0 if edge==0 else 1<<generator("extra",slot,edge)
            word = [(a,1),(b,1),(a,-1),(b,-1),(z,1),(c,1),(z,-1),(c,-1)]
            desired.append(((a,b),(z,c)))
            # Work on an abstract disk with a separate label for each of
            # the 24 boundary positions. Its quotient has repeated basepoints.
            outer, run, pot = [], 0, []
            for g,orientation in word:
                outer += loop(g,orientation)
                pot += [run,run,run^(1<<g)]
                run ^= 1<<g
            assert len(outer)==24 and run==0
            R = [put_boundary(1,k) for k in range(24)]
            A = [u,v]+[put_boundary(2,k) for k in range(2,24)]
            potentials = {x:0 for x in R+A}
            potentials[center]=potentials[u]=potentials[v]=extra
            sub = set()
            for k in range(24):
                l = (k+1)%24
                potentials[outer[k]],potentials[outer[l]] = pot[k],pot[l]
                triangle(outer[k],outer[l],R[l])
                triangle(outer[k],R[l],R[k])
                triangle(R[k],R[l],A[l])
                triangle(R[k],A[l],A[k])
                triangle(center,A[k],A[l])
            assert len(sub)==120
            incidences = Counter(e for t in sub for e in combinations(t,2))
            assert all(n==2 for n in incidences.values())
            assert betti(sub)==[1,4,1]
            surfaces.append(sub)
            all_triangles.update(sub)

    E = sorted(edge_set(all_triangles))
    W = list(range(len(v_labels)))
    r = len(h_labels)
    block = n-1
    slots = len(graphs)
    total = slots*block
    assert r==2 + slots*(n+2*block-2)
    assert compressed_betti(all_triangles)==[1,r,total]
    if not full:
        assert betti(all_triangles)==[1,r,total]
    assert len(all_triangles)==total*120-slots*(block-1)
    assert set(cochain)==set(E)
    for a,b,c in all_triangles:
        assert cochain[a,b]^cochain[a,c]^cochain[b,c]==0
    assert normalized_rank(E,cochain)==r
    for tri, pairs in zip(surfaces,desired,strict=True):
        aw = [0]*r
        expected = [0]*r
        for i,j in pairs:
            expected[i] ^= 1<<j
            expected[j] ^= 1<<i
        for a,b,c in tri:
            mask = cochain[a,b]
            while mask:
                g = mask.bit_length()-1
                aw[g] ^= cochain[b,c]
                mask ^= 1<<g
        assert aw==expected
    # Actual flag subdivision, with one edge deleted per inactive slot.
    labels = [(v,) for v in W]+E+sorted(all_triangles)
    ids = {label:i for i,label in enumerate(labels)}
    marked = [canonical(ids[(x,)],ids[x,y]) for x,y in marker_edges]
    expanded = {}
    for tri in sorted(all_triangles):
        expanded[tri] = {
            canonical(ids[(a,)],ids[canonical(a,b)],ids[tri])
            for a,b,c in permutations(tri)
        }
    sd = {simplex for patch in expanded.values() for simplex in patch}
    sde = edge_set(sd)
    relative = []
    for edge in marked:
        deleted = [t for t in sd if set(edge).issubset(t)]
        assert len(deleted)==block+1
        image = []
        for face in surfaces:
            local = set().union(*(expanded[t] for t in face))
            mask = sum(1<<j for j,t in enumerate(deleted) if t in local)
            image.append(mask)
        assert rank_f2(image)==block
        assert sorted(x.bit_count() for x in image)==[0]*(total-block)+[2]*block
        relative.append({"incident_triangles":len(deleted),"relative_image_rank":rank_f2(image)})
    states = {}
    del expanded
    # All four subsets occur.
    masks = range(4)
    for bitmask in masks:
        removed = {marked[j] for j in range(slots) if not bitmask & (1<<j)}
        state = [t for t in sd if not removed.intersection(combinations(t,2))]
        assert edge_set(state)==sde-removed
        b = compressed_betti(state)
        if not full:
            assert betti(state)==b
        assert b==[1,r,block*bitmask.bit_count()]
        states[f"{bitmask:0{slots}b}"]=b
    report = {"original_fvector":[len(W),len(E),len(all_triangles)],
            "subdivision_fvector":[len(labels),len(sde),len(sd)],
            "surfaces":len(surfaces),"independent_H1_generators":r,
            "AW_pairings":r*r*len(surfaces),
            "relative_blocks":relative,"activated_betti":states,
            "scope":"one group, two four-vertex graphs, topology only"}
    if full:
        report["scope"]="one group, two slots, one 128-vertex path and one 128-vertex star, shared centre"
        report["compressed_schedule"] = check_schedule(
            n,graphs,v_labels,h_labels,surfaces,ids,sde,marked)
    return report


def check_schedule(n,graphs,vlabels,hlabels,surfaces,ids,sde,marked):
    """Explicit changing edge times; the common tail is in lexicographic order."""
    h,b = n//2,n-1
    N = 1+len(ids)
    assert all((2*i,2*i+1) in graphs[0] for i in range(h))
    assert all(a==0 for a,c in graphs[1])
    # Cubes of the two sides of (29) for M=2.
    assert 4*h**3 > 64*b*b
    assert N==12+2*(340*b+7)
    assert all(e in sde for e in marked)
    base = vlabels[("base",)]
    connected = [ids[(base,)]]
    for kind in ("a","shared_z","c"):
        for tag,g in hlabels.items():
            if tag[0]!=kind:
                continue
            u = vlabels[("axis",g,0)]
            v = vlabels[("axis",g,1)]
            for label in (canonical(base,u),(u,),canonical(u,v),(v,),canonical(base,v)):
                connected.append(ids[label])
    assert len(set(connected))==len(connected)
    # Extend to all of sd(K^(1)) by breadth first search.
    adjacency = [[] for _ in ids]
    for i,j in sde:
        adjacency[i].append(j)
        adjacency[j].append(i)
    skeleton = {idx for label,idx in ids.items() if len(label)<3}
    seen = set(connected)
    for i in connected:
        for j in sorted(adjacency[i]):
            if j not in seen and j in skeleton:
                seen.add(j)
                connected.append(j)
    assert seen==skeleton
    seen.clear()
    for i in connected:
        assert not seen or any(j in seen for j in adjacency[i])
        seen.add(i)

    # Record the restriction of each quotient sphere coordinate to H^2(K).
    image = {}
    for i,face in enumerate(surfaces):
        for tri in face:
            image[ids[tri]] = image.get(ids[tri],0) ^ (1<<i)
    private = [min(ids[t] for t in face if image[ids[t]]==1<<i)
               for i,face in enumerate(surfaces)]
    fixed = sorted(set(image)-set(private))
    assert set(connected+fixed+private)==set(range(N-1))
    assert len(connected)+len(fixed)+len(private)==N-1
    perm = [(i//b ^ 1)*b+(i%b) for i in range(2*b)]
    def phi(x):
        result = 0
        while x:
            i = x.bit_length()-1
            result ^= 1<<perm[i]
            x ^= 1<<i
        return result
    for i,k in enumerate(private):
        assert phi(image[k])==image[private[perm[i]]]
    for k in fixed:
        correction = phi(image[k])^image[k]
        assert phi(correction)==correction

    # All variable times are in two batches. The remaining edges are shared.
    common_prefix = len(sde)-2
    stride = b+1
    first_activation = common_prefix+1
    first_cone = first_activation+3*stride+stride+1
    first_removal = first_cone+len(connected)+len(fixed)
    orders = [(0,1),(1,0)]
    schedules = []
    for order in orders:
        data = {}
        for j,slot in enumerate(order):
            data[marked[slot]] = first_activation+j*stride
            for k in range(b):
                data[(private[slot*b+k],N-1)] = first_removal+j*stride+k
        assert len(data)==2*(b+1) and len(set(data.values()))==len(data)
        assert all(common_prefix<v<first_cone or first_removal<=v for v in data.values())
        schedules.append(data)
    assert set(schedules[0])==set(schedules[1])
    assert sorted(schedules[0].values())==sorted(schedules[1].values())
    assert all(abs(v-schedules[1][e])==stride for e,v in schedules[0].items())
    for i,j in enumerate(perm):
        assert schedules[0][private[i],N-1]==schedules[1][private[j],N-1]
    all_pairs = N*(N-1)//2
    tail = all_pairs-len(sde)-(N-1)
    assert tail>=0
    H = max(schedules[0].values())+tail+1
    R = 8*N*H
    gram_slack = R*R-N*(2*R*H+H*H)
    assert gram_slack>0
    return {"N":N,"all_unordered_pairs":all_pairs,"variable_edges":len(schedules[0]),
            "shared_tail_unexpanded":tail,"input_distance":stride,
            "max_time_change":stride,"gram_slack":gram_slack,
            "cubic_ETG_lower_minus_upper":4*h**3-64*b*b,
            "private_sphere_labels":len(private),"fixed_sphere_labels":len(fixed)}


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    print(json.dumps(build("--full" in sys.argv),indent=2))

