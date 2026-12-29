"""Small tests for the proposed replicated optional clauses and the distinct rank-six example."""
from collections import defaultdict
from itertools import combinations, pairwise, permutations, product
from check import local, offset, branch, clip, audit_masks, singleton_pairs, witness


def replicated(copies=3, groups=2):
    P,Z,paths,centers = {},{},[],[]
    def post(b,t):
        c = len(centers)
        centers.append((b,(0,-96*t,0,96*t)))
        def at(i,v,m=-2):
            return offset(local(b,i,v,m),centers[c][1])
        P[c,0,'U'],Z[c,0,'C'] = at(0,(0,0,0)),at(0,(0,0,0),0)
        for i in range(3):
            P[c,i,'V'] = at(i,(-1,-1,1))
            P[c,i,'a'] = at(i,(-1,0,0))
            P[c,i,'b'] = at(i,(-2,-1,0),-3)
            Z[c,i,'D'] = at(i,(-1,1,1),0)
            Z[c,i,'T'] = at(i,(0,0,1),0)
        return c

    def link(start,stop,height,lane=None):
        def arm(c,i,kind):
            b,shift = centers[c]
            a = [offset(x,shift) for x in branch((b,i,kind),64+16*height)]
            if lane is not None:
                x,y,z,_ = a[-1]
                a.append(local(0,0,(lane,y,z)))
            return a
        row = clip(arm(*start,'r')+arm(*stop,'a')[::-1])
        f = len(paths)
        X = [(*start,'r')]+[(f,k,'p') for k in range(1,len(row))]
        P.update(zip(X,row))
        X += [(*stop,'b'),(*stop,'a')]
        Y = [(f,k,'e') for k in range(len(X)-1)]
        for y,(a,b) in zip(Y,pairwise(X)):
            Z[y] = tuple(map(max,P[a],P[b]))
        paths.append((X,Y))

    # All-positive triple at each position. Insert a chain between baseline twins.
    for b in range(groups):
        u,v = post(2*b,0),post(2*b+1,0)
        lane = 192*b+48
        normal = [(v,0),(u,1),(v,1),(u,2),(v,2),(u,0)]
        for i,(x,y) in enumerate(pairwise(normal)):
            link(x,y,15+5*b+i)
        prev,height = (u,0),13
        for k in range(copies):
            twins = post(2*b,2*k+1),post(2*b,2*k+2)
            for j,(i,c) in enumerate(product(range(3),twins)):
                link(prev,(c,i),height,lane)
                prev,height = (c,i), 1+6*(k%2)+j
        link(prev,(v,0),14,lane)
    assert len(P)==len(Z)==len(set(P.values()))==len(set(Z.values()))
    cells = defaultdict(list)
    for x,p in P.items():
        cells[tuple(t//4 for t in p[:3])].append(x)
    A,B = {},{}
    for y,z in Z.items():
        hit = [x for g in product(*(range(t//4-1,t//4+2) for t in z[:3])) for x in cells[g]]
        A[y] = {x for x in hit if all(a<=b+1 for a,b in zip(z,P[x]))}
        B[y] = {x for x in hit if all(a<=b for a,b in zip(P[x],z))}
    m = len(centers)
    deg = audit_masks(m,paths,A,B)
    pairs = singleton_pairs({x for x in P if x[2]=='a'},paths,m)
    witness(pairs,range(m),A,B)
    print('Replicated positions', m, 'paths',len(paths),'list length',len(P),'degrees',deg)


def distinct():
    def cyc(v):
        return [v[-i:]+v[:-i] for i in range(3)]
    X = cyc((4,-2,-6))+[(-1,-2,-2),(-2,-2,-2),(0,0,0)]
    Y = cyc((-1,1,-5))+cyc((1,-3,-3))
    D = [(1,0,0),(0,1,0),(1,1,1)]
    E = [(1,0,0),(0,1,0),(-1,-1,1)]
    I = [tuple(int(i==j) for j in range(3)) for i in range(3)]
    A = [I[i]+E[i] for i in range(3)]
    A += [tuple(a-b for a,b in zip(I[i],I[i-1]))+tuple(-a for a in E[i-1])
          for i in range(3)]
    B = [I[i-1]+I[i] for i in range(3)]
    B += [tuple(r[j]-r[(j+1)%3] for j in range(3))+tuple(-a for a in r) for r in D]
    n = range(6)
    for j,i in product(n,repeat=2):
        assert sum(A[j][k]*B[k][i] for k in n)==(i==j)
        assert not A[j][i] or all(q<=p+3 for p,q in zip(X[i],Y[j]))
        assert not B[i][j] or all(p<=q+3 for p,q in zip(X[i],Y[j]))
    def cost(i,j):
        return max(abs(p-q) for p,q in zip(X[i],Y[j]))
    assert len(set(X+Y)) == 12 and min(cost(0,j) for j in n) == 3
    assert min(max(cost(i,j) for i,j in enumerate(p)) for p in permutations(n)) == 5
    print('Distinct rank-six example passes for dI = 3 and dB = 5')


def five_disk(n=5):
    """Alternating diagonals and an extra zero-grade ear on each used strip edge."""
    triangles,rectangles = [],[]
    grades = {i:(0,0) for i in range(6*n+2)}
    for j in range(3*n):
        p,q = 2*j,2*j+1
        if j%3:
            triangles.extend([(p,q,p+2),(q,q+2,p+2)])
        else:
            triangles.extend([(p,q,q+2),(p,p+2,q+2)])
        if j%3 == 1:
            o,w,t,u,h = range(len(grades),len(grades)+5)
            triangles.extend([(p,p+2,o),(o,p,w),(o,w,h),(w,t,h),(t,u,h),(u,o,h)])
            a,c,b,d = j,n-j//3,3*n+2,2*n+1+j%2
            rectangles.append((a,c,b,d))
            grades.update({o:(0,0),t:(a,c),w:(b,c),u:(a,d),h:(b,d)})
    edges = defaultdict(int)
    adj = defaultdict(set)
    for triangle in triangles:
        for x,y in combinations(sorted(triangle),2):
            edges[x,y] += 1
            adj[x].add(y)
            adj[y].add(x)
            assert (grades[x][0]-grades[y][0])*(grades[x][1]-grades[y][1])>=0
    assert len(grades)-len(edges)+len(triangles)==1
    assert max(edges.values())==2 and max(map(len,adj.values()))==5
    boundary = {v for e,m in edges.items() if m==1 for v in e}
    assert len(grades)-len(boundary)==n
    full = {frozenset(t) for t in triangles}
    assert all(frozenset((x,y,z)) in full for x,y in edges for z in adj[x]&adj[y])
    assert all(not (adj[x]&adj[y]&adj[z]) for x,y,z in triangles)
    xs,ys = zip(*grades.values())
    for a,b in product(set(xs),set(ys)):
        active = {i for i,(x,y) in grades.items() if x<=a and y<=b}
        chi = len(active)-sum(active.issuperset(e) for e in edges)+sum(active.issuperset(t) for t in full)
        parts = 0
        while active:
            parts += 1
            todo = [active.pop()]
            while todo:
                neighbors = active & adj[todo.pop()]
                active -= neighbors
                todo.extend(neighbors)
        assert chi == parts == 1+sum(x<=a<u and y<=b<v for x,y,u,v in rectangles)
    print('Flag disk with maximum degree five, vertices',len(grades),'interior',n)


if __name__ == '__main__':
    assert __debug__
    distinct()
    five_disk()
    replicated()
