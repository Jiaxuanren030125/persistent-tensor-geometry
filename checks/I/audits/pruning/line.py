"""Independent 1D interval-algorithm audit of the last construction."""
from pathlib import Path
import runpy
import argparse
import json
base=Path(__file__)
lib=runpy.run_path(str(base.with_name("rectangles.py")))
groups=lib["groups"]
rho=lib["rho"]


def model(s,side):
    n=s*(s.bit_length()-1)
    c=n*s
    W,T,O=5*c,11*c,16*c
    records=[(i*s,O-i*s) for i in range(n)]
    if side=="M":
        records[0]=(0,O-c)
    for d,st in groups(s,n):
        if d==4*c:
            continue
        for b in st:
            records.append((b,d))
            records.append((O-d,O-b))
    records.extend((b,T) for b in range(0,T,s))
    records.extend((W,d) for d in range(W+s,O+1,s))
    return records,n,O


def prune(B,h):
    birth=[b for b,d in B]
    death=[d for b,d in B]
    edges=[]
    for i,(b,d) in enumerate(B):
        edges.extend((i,j) for j,(bb,dd) in enumerate(B) if bb<=b+h<dd<=d+h)
    # I_i starts at the first p for which every visible successor j
    # contains p or has ended at p+h. K_i starts where the diagonal
    # map dies or a predecessor already in K can map into i.
    I=birth[:]
    changed=True
    while changed:
        changed=False
        for i,j in edges:
            t=min(I[j],death[j]-h)
            if I[i]<t:
                I[i]=t
                changed=True
    K=[max(i,d-h) for i,d in zip(I,death)]
    changed=True
    while changed:
        changed=False
        for i,j in edges:
            k=max(I[j],K[i])
            if K[j]>k:
                K[j]=k
                changed=True
    return list(zip(I,K)),len(edges)


def run():
    stats=[]
    for s in (4,8):
        for side in ("M","N"):
            B,n,O=model(s,side)
            c=n*s
            out={}
            hvals=sorted(set(range(s+1))|{s+2,4*c,5*c,6*c,11*c,15*c,16*c}) if s==4 else list(range(s+1))
            edges=0
            for h in hvals:
                V,e=prune(B,h)
                edges+=e
                out[h]=V
                if h>=s:
                    assert all(a>=b for a,b in V),(s,side,h,next((i,p,B[i]) for i,p in enumerate(V) if p[0]<p[1]))
                else:
                    for i in range(n):
                        a,b=B[i]
                        expected=(rho(a,h,s),O-rho(O-b,h,s)-h)
                        assert V[i]==expected,(s,side,h,i,B[i],V[i],expected)
                    if h:
                        for i in range(n,len(B)):
                            a,b=V[i]
                            u,v=out[h-1][i]
                            assert a>=b or (u<=a and b<=v),(s,side,h,i,B[i],V[i],out[h-1][i])
            stats.append(dict(step=s,side=side,bars=len(B),block_morphisms=edges,shifts=hvals))
    return stats


if __name__=="__main__":
    ag=argparse.ArgumentParser(description=__doc__)
    ag.add_argument("--write",action="store_true")
    ns=ag.parse_args()
    out=run()
    path=base.with_name("line.json")
    if ns.write:
        path.write_text(json.dumps(out,indent=2,sort_keys=True)+"\n",encoding="utf8")
    else:
        assert json.loads(path.read_text(encoding="utf8"))==out
    print(json.dumps(out,sort_keys=True))
