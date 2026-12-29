"""Independent boundary-reduction sanity check for Section 10. No local link tests."""
from pathlib import Path
from itertools import combinations
from random import Random
from json import loads,dumps
import sys
data=loads(Path(__file__).with_name('polyhedral.json').read_text(encoding='utf8'))
R=data['tied_template']
sh=data['shift']
def chain(m,rand):
    coords={};charts=[]
    A=[R[0][k]+R[1][k]for k in (0,1)]
    B=[R[10][k]+R[11][k]for k in (0,1)]
    for t in range(m):
        g=[]
        for r in R:
            u=tuple((-1)**t*r[k]+(t%2)*B[k]+(t//2)*(B[k]-A[k])for k in (0,1))
            g.append(coords.setdefault(u,len(coords)))
        charts.append(g)
    scale=10**12
    X=[tuple(a*scale+rand.randint(-10**7,10**7) for a in v) for v in coords]
    return X,charts
def transform(X,G,bits):
    Y=[None]*len(X)
    for t,g in enumerate(G):
        delta=(X[g[9]][1]-X[g[5]][1])-(X[g[4]][1]-X[g[0]][1]) if bits>>t&1 else 0
        candidate=[(X[j][0],X[j][1]+delta*c)for j,c in zip(g,sh)]
        offsets={Y[j][1]-v[1]for j,v in zip(g,candidate) if Y[j] is not None}
        assert len(offsets)==int(t>0)
        shift=next(iter(offsets),0)
        for j,(x,y) in zip(g,candidate):
            u=(x,y+shift)
            assert Y[j] is None or Y[j]==u
            Y[j]=u
    return Y
def distances(X):
    n=len(X)
    out={}
    for i,j in combinations(range(n),2):
        u,v=abs(X[i][0]-X[j][0]),abs(X[i][1]-X[j][1])
        assert u!=v
        out[i,j]=max(u,v)
    assert len(set(out.values()))==len(out)
    return out
def reduce_boundary(D,p,n):
    # H0,H1 need only vertices, edges and triangles.
    E=sorted(D,key=D.get)
    index={e:i for i,e in enumerate(E)}
    def intervals(cols,lowtime,hightime):
        pivots={}
        bars=[]
        for j,terms in enumerate(cols):
            z={k:u%p for k,u in terms}
            while z:
                i=max(z)
                if i not in pivots:
                    inv=pow(z[i],-1,p)
                    pivots[i]={k:u*inv%p for k,u in z.items()}
                    if lowtime[i]!=hightime[j]:bars.append((lowtime[i],hightime[j]))
                    break
                f=z[i]
                for k,u in pivots[i].items():
                    w=(z.get(k,0)-f*u)%p
                    if w==0:z.pop(k,None)
                    else:z[k]=w
        return sorted(bars)
    te=[D[e]for e in E]
    h0=intervals((((i,-1),(j,1))for i,j in E),[0]*n,te)
    tri=sorted((max(D[i,j],D[j,k],D[i,k]),i,j,k)for i,j,k in combinations(range(n),3))
    h1=intervals((((index[i,j],1),(index[j,k],1),(index[i,k],-1))for _,i,j,k in tri),te,[t[0]for t in tri])
    assert len(h0)==n-1
    return h0,h1
def main():
    rand=Random(70003843)
    summary=[]
    for m in (1,2,3):
        X,G=chain(m,rand);n=len(X);assert n==10*m+2
        ref={};spectra=set()
        critical={tuple(sorted((g[i],g[j]))) for _,i,j,_ in data['critical']for g in G}
        for bits in range(1<<m):
            Y=transform(X,G,bits)
            assert transform(Y,G,bits)==X
            D=distances(Y)
            spectra.add(tuple(sorted(D.values())))
            for p in (2,3,5):
                bars=reduce_boundary(D,p,n)
                assert bars==ref.setdefault(p,bars)
                endpoints={value for h in bars for bar in h for value in bar if value}
                assert endpoints=={D[e]for e in critical}
        assert len(spectra)==1<<m
        summary.append(dict(points=n,distinct_spectra=len(spectra),finite_bars=[len(h)for h in ref[2]],primes=list(ref)))
    return summary
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions must be enabled')
    r=dumps(main(),indent=2)+'\n'
    if '--write' in sys.argv:Path(__file__).with_suffix('.json').write_text(r,encoding='utf8')
    else:assert Path(__file__).with_suffix('.json').read_text(encoding='utf8')==r
    print(r)
