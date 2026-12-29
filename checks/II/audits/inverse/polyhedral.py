"""Exact finite certificate for the max-norm result. Python 3.10+, standard library."""
from itertools import combinations
from pathlib import Path
import sys, json

P=((95159,56448),(1081720,-998059),(2006066,-1944945),(3026256,-2997487),
   (1014234,1060763),(2094794,47361),(3019479,-953578),(4069496,-1968398),
   (2070405,2032932),(3071912,1052206),(4040816,52135),(5016633,-978404))
s=(0,0,0,0,1,0,0,-1,0,-1,-1,-1)
R=tuple((x,y+265*c) for ((x,y),c) in zip(P,s))
seams=((0,1),(10,11))
def d(x,y):
    return max(abs(x[0]-y[0]),abs(x[1]-y[1]))
def comp(v,neighbours):
    seen=set()
    q=[v]
    while q:
        x=q.pop()
        if x not in seen:
            seen.add(x)
            q.extend(sorted(set(neighbours(x))-seen))
    return seen
def forms(m,parity):
    cells=[]
    pts={}
    charts=[]
    for h in range(m):
        a,b=seams[(h+parity)%2]
        sign=(-1)**(h+parity)
        v=(0,0) if h==0 else tuple(cells[-1][b][j]-sign*R[a][j] for j in (0,1))
        cells.append([tuple(v[j]+sign*x[j] for j in (0,1)) for x in R])
        charts.append([pts.setdefault(x,len(pts)) for x in cells[-1]])
    assert len(pts)==10*m+2
    return list(pts),charts

def local(X,expected=None):
    n=len(X)
    D=[[d(x,y)for y in X]for x in X]
    critical={}
    for i,j in combinations(range(n),2):
        t=D[i][j]
        mandatory={k for k in range(n) if k not in (i,j) and max(D[i][k],D[j][k])<t}
        possible={k for k in range(n) if k not in (i,j) and max(D[i][k],D[j][k])<=t}
        seen=comp(min(mandatory),lambda k:{l for l in mandatory if D[k][l]<t}) if mandatory else set()
        if seen and all(any(D[k][l]<t for l in seen)for k in possible):
            # The mandatory connected component covers all possible shorter neighbours.
            continue
        # Require either an empty possible set, or a definite disconnection even
        # with *all* ties included in the shorter link.
        if possible:
            assert mandatory, (i,j,t,'ambiguous empty link')
            enlarged=comp(min(mandatory),lambda k:{l for l in possible if D[k][l]<=t})
            assert mandatory-enlarged,(i,j,t,'ambiguous link')
        critical[i,j]=t
    if expected is not None:
        assert critical==expected, (set(critical)^set(expected))
    return critical,D

def main():
    C,D=local(R)
    assert len(C)==23
    e,f=(0,4),(5,9)
    assert C[e]==C[f]==1004580
    colours={k:set() for k in (0,1)}
    for i,j in C:
        x,y=abs(R[i][0]-R[j][0]),abs(R[i][1]-R[j][1])
        assert x!=y
        k=int(y>x)
        colours[k].add((i,j))
        assert not k or (i,j) in (e,f) or s[i]==s[j]
    assert {e,f}<=colours[1]
    for k in (0,1):
        assert len(comp(0,lambda v:{b if a==v else a for a,b in colours[k] if v in (a,b)}))==12
    for mask in range(1,2**12-1):
        assert sum((mask>>i)&(mask>>j)&1 for i,j in C)<=2*mask.bit_count()-2
    early={(i,j)for i,j in combinations(range(12),2)if D[i][j]<=C[e]}
    assert len(early)==7 and early<=set(C)
    N=lambda v:{b if a==v else a for a,b in early if v in (a,b)}
    assert len({frozenset(comp(i,N)) for i in range(12)})==12-len(early)
    for i,j in seams:
        assert j not in comp(i,N)
    assert abs(R[8][1]-R[10][1])>abs(R[8][0]-R[10][0])
    checks=[]
    for h in (0,1):
        for m in range(1,6):
            X,G=forms(m,h)
            ref={tuple(sorted([g[i],g[j]])):t for (i,j),t in C.items() for g in G}
            assert len(ref)==22*m+1
            crit,W=local(X,ref)
            assert all((i,j) in ref for i,j in combinations(range(len(X)),2)
                       if W[i][j] in set(C.values()) or W[i][j]<=C[e])
            assert all(W[i][j]>5500000 for i,j in combinations(range(len(X)),2)
                      if not any(abs(k-l)<=2 for k,g in enumerate(G) if i in g
                               for l,r in enumerate(G) if j in r))
            checks.append({'first_parity':h,'cells':m,'vertices':len(X),
                           'pairs':len(X)*(len(X)-1)//2,'critical':len(crit)})
    return dict(tied_template=R,shift=s,critical=[(t,i,j,int((i,j) in colours[1])) for (i,j),t in sorted(C.items(),key=lambda z:z[1])],
                proper_nonempty_subsets=2**12-2,early_edges=sorted(early),robust_windows=checks)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    result=json.dumps(main(),indent=2)+'\n'
    if '--write' in sys.argv:
        Path(__file__).with_suffix('.json').write_text(result,encoding='utf8')
    else:
        assert Path(__file__).with_suffix('.json').read_text(encoding='utf8')==result
    print('All max-norm certificates passed.')
