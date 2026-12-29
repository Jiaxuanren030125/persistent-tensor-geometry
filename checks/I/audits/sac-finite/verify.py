"""Small, exact checks of the explicit six-by-six bifiltration in RESULT §§5–6.

The script constructs projective and injective terms and computes cochain Hom
groups by their differentials. It uses no third-party packages. It tests
representative short complexes, never an exhaustive claim over all valid probes.
"""
from pathlib import Path
from itertools import product, combinations
from collections import defaultdict
import json, sys
I=list(product(range(6),repeat=2))
u=(2,1); x=(3,1); r=(1,3); y=(4,2); s=(2,4); f=(4,3)
def le(a,b):return a[0]<=b[0] and a[1]<=b[1]
def shift(a,S):return (a[0]+int(0 in S),a[1]+int(1 in S))
def require(z,*info):
    if not z:raise ValueError(*info)
def idx(v,i):
    if i==0 and le(u,v) and (le(v,x) or le(v,s)):return 0
    if i==1 and le(r,v) and (le(v,s) or le(v,f)):return 0 if v==s else 1
    if i==2 and le(y,v) and le(v,f):return 1 if v==f else 2
    return -1
def basis(a):return [i for i in range(3) if idx(a,i)==i]
def image(a,b,i):return idx(b,i) if idx(a,i)==i else -1
def test_A():
    count=0
    for a,b,c in product(I,repeat=3):
        if le(a,b) and le(b,c):
            for i in basis(a):
                require(image(b,c,image(a,b,i))==image(a,c,i),a,b,c,i)
                count+=1
    require(sum(len(basis(v)) for v in I)==11)
    for a in x,s:
        require(len(basis(a))==1)
        require(not basis(shift(a,(0,))) and not basis(shift(a,(1,))))
    return count
def make(w):
    # An index is (copy, southwest corner, basis slot, subset of axes).
    def degree(a):return -a[0]-len(a[3])
    def corner(a):return shift(a[1],a[3])
    rows=[(j,a,i,S) for j in range(w-1) for a in I for i in basis(a)
          for S in ((),(0,),(1,),(0,1))]
    rows.append((w-1,y,2,()))
    d={v:{} for v in rows}
    for v in rows:
        j,a,i,S=v
        for off,t in enumerate(S):
            b=shift(a,(t,));T=tuple(l for l in S if l!=t)
            k=image(a,b,i);sign=(-1)**(off+j)
            d[v][(j,a,i,T)]=sign
            if k>=0:d[v][(j,b,k,T)]=-sign
        if a==x and S==(0,1):d[v][(j+1,y,2,())]=1
    for v in d:
        require(corner(v)!=(5,5) and min(corner(v))>=1)
        sums=defaultdict(int)
        for vv,k in d[v].items():
            require(degree(vv)==degree(v)+1 and le(corner(vv),corner(v)))
            for vvv,l in d[vv].items():sums[vvv]+=k*l
        require(not any(sums.values()),'d^2',v)
    target=(0,u,0,())
    require(not any(target in dx and le(corner(i),u) for i,dx in d.items()))
    return {v:(degree(v),corner(v)) for v in rows},d,target

def cone(w,split):
    Z,d,t=make(w)
    labels={(v,b):(a+b,j,b) for v,(a,j) in Z.items() for b in (0,1)}
    diff={(v,b):{(u,b):(-1)**b*sign for u,sign in d[v].items()}
          for v,b in labels}
    if not split:diff[t,0][t,1]=1
    return labels,diff

def rank(A,p):
    basis={}
    for col in A:
        v={i:a%p for i,a in col.items() if a%p}
        while v:
            i=max(v);a=v[i]
            if i not in basis:
                z=pow(a,-1,p)
                basis[i]={k:v0*z%p for k,v0 in v.items()}
                break
            for j,c in basis[i].items():
                b=(v.get(j,0)-a*c)%p
                if b:v[j]=b
                elif j in v:del v[j]
    return len(basis)
def alive(grade,kind,a):return le(a,grade) if kind else le(grade,a)

def cohom(W,p):
    Y,d=W
    out={}
    for a in I:
        by=defaultdict(list)
        for v,(j,grade,kind) in Y.items():
            if alive(grade,kind,a):by[j].append(v)
        rs={}
        for j,terms in by.items():
            targets=set(by.get(j+1,[]));later=set(by.get(j+2,[]))
            cols=[]
            for v in terms:
                col={t:s for t,s in d[v].items() if t in targets}
                check=defaultdict(int)
                for t,s in col.items():
                    for tt,ss in d[t].items():
                        if tt in later:check[tt]+=ss*s
                require(not any(check.values()),'offdiagonal d^2',a,j,v)
                cols.append(col)
            rs[j]=rank(cols,p)
        for j,L in by.items():
            k=len(L)-rs.get(j,0)-rs.get(j-1,0)
            require(k>=0)
            if k:out[j,a]=k
    return out

def hom_rank(P,W,p):
    S,dP=P; T,dT=W
    into=defaultdict(list)
    for i,row in dP.items():
        for j,c in row.items():into[j].append((i,c))
    Y=defaultdict(list)
    for j,(e,a,kind) in T.items():Y[e].append(j)
    def state(k):
        return [(i,j) for i,(d,x) in S.items() for j in Y[d+k] if alive(*T[j][1:],x)]
    def differential(k):
        target=set(state(k+1))
        for i,j in state(k):
            c={}
            for v,s in dT[j].items():
                if (i,v) in target:c[i,v]=s
            for v,s in into[i]:
                if (v,j) in target:c[v,j]=s*(1 if k==-1 else -1)
            yield c
    return len(state(0))-rank(differential(-1),p)-rank(differential(0),p)
def run():
    t=test_A(); out=[];num=0;highest=0
    for w in range(2,8):
        X=cone(w,True);Y=cone(w,False);Z,d,target=make(w)
        for p in [2,3,5]:
            a=cohom(X,p);b=cohom(Y,p)
            require(a==b)
            highest=max(highest,max(a.values()))
            require(highest<=2)
            require(all(1-w<=j<=0 for j,_ in a))
            require([v for (j,z),v in a.items() if z==(5,5)]==[1])
            bigger=hom_rank((Z,d),X,p);smaller=hom_rank((Z,d),Y,p)
            require(bigger>smaller,'detect',w,p,bigger,smaller)
            out.append([w,p,bigger,smaller])
            for lb in range(-w,1):
                for ub in range(lb,min(lb+w,1)):
                    keep={i:v for i,v in Z.items() if lb<=v[0]<=ub}
                    diff={i:{j:c for j,c in d[i].items() if j in keep} for i in keep}
                    require(hom_rank((keep,diff),X,p)==hom_rank((keep,diff),Y,p),lb,ub)
                    num+=1
    return dict(block_compositions=t,full_width_Hom=[{'width':w,'p':p,'split':a,'cone':b} for w,p,a,b in out],
                short_truncation_pairs=num,max_seen_cohomology_dimension=highest)
if __name__=='__main__':
    res=run()
    f=Path(__file__).with_name('verified.json')
    if '--write' in sys.argv:f.write_text(json.dumps(res,indent=2)+'\n',encoding='utf8')
    else:require(json.loads(f.read_text(encoding='utf8'))==res)
    print(json.dumps(res,indent=2))
