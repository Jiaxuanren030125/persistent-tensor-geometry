"""Finite checks of optional Section 10, over F3. Scale the unit by m."""
from collections import Counter
from itertools import product
import json

def notzero(v):
    return {j:x%3 for j,x in v.items() if x%3}

def belongs(v,sp):
    if not v:return True
    if len(sp)==1:return any(v==notzero({i:a*x for i,x in sp[0].items()}) for a in (1,2))
    cols=[set(x) for x in sp]
    support=set().union(*cols)
    if not set(v)<=support:return False
    for coef in product(range(3),repeat=len(sp)):
        w={i:sum(a*col.get(i,0) for a,col in zip(coef,sp)) for i in support}
        if notzero(w)==v:return True
    return False

def test(m,b,c):
    assert 2*m<c<3*m and c<=2*b and b<=c-m
    h=3*m-c
    bars=[{},{}]
    for side,loc in enumerate('LR'):
        o=8*m*side
        bars[side][loc+'A']=(o,o+2*c)
        bars[side][loc+'D']=(o+m+b,o+2*c-m-b)
        bars[1-side][loc+'1']=(o+m,o+2*c-m)
        bars[1-side][loc+'2']=(o+b,o+2*c-b)
    tracks=[]
    for a in (0,1):
        start,stop=((m,8*m+b),(b,9*m))[a]
        knots=list(range(start,stop-h,h))+[stop-h,stop]
        for i in (1,2):
            ids=[]
            for j,z in enumerate(knots):
                p='pn'[a]+str(i)+'_'+str(j)
                bars[a][p]=(z,z+2*m)
                bars[1-a][p]=(z+m,z+3*m)
                ids.append(p)
            tracks.append((a,i,knots,ids))
    def live(a,t,x):
        u,v=bars[a][x]
        return u<=t<v
    def clean(a,t,v):
        return notzero({i:x for i,x in v.items() if live(a,t,i)})
    def marks(row,t):
        out=[]
        for a,i,z,path in tracks:
            for j in range(1,len(path)):
                out.append([clean(row,t,{path[j-1]:1,path[j]:1})] if t>=z[j]+(row!=a)*m else [])
            for side,loc in enumerate("LR"):
                vec=side==a
                p=path[-1] if side else path[0]
                sig=1 if side==0 else 2
                chosen=loc+str(i);other=loc+str(3-i)
                u=t-8*m*side
                if row==a and vec:
                    M=[{p:1,loc+'A':1}] if u>=m else []
                    if u>=3*m:M.append({loc+'D':1})
                elif row!=a and vec:
                    M=[{p:1,chosen:sig},{other:1}] if u>=2*m else []
                elif row==a and not vec:
                    M=[{p:1,chosen:1}] if u>=b else []
                    if u>=b+2*m:M.append({other:1})
                else:
                    M=[{p:1,loc+'A':1},{loc+'D':1}] if u>=b+m else []
                out.append([clean(row,t,v) for v in M])
        return out
    def transform(a,t,mode,v):
        s=(m,b,c)[mode]
        val={}
        for tag,x in v.items():
            if tag[0] in 'LR':
                loc=tag[0];lab=tag[1]
                side=int(loc=='R')
                if mode==1:
                    target={'A':'2','D':'1','2':'A','1':'D'}[lab]
                    neg=(a==0 and side==0 and lab=='D') or (a==1 and side==1 and lab=='A')
                else:
                    target={'A':'1','D':'2','1':'A','2':'D'}[lab]
                    neg=(mode==0 and side==1 and a==1)
                val[loc+target]=-x if neg else x
            else:
                if tag[0]!='pn'[a] or int(tag[1])!=(2 if mode==1 else 1):continue
                val[tag]=-x if mode==2 and a and tag in ends else x
        return clean(1-a,t+s,val)
    ends={p[-1] for a,i,z,p in tracks}
    issues=Counter()
    lists={(a,t):marks(a,t) for a in (0,1) for t in range(23*m+1)}
    for a,t in product((0,1),range(19*m)):
        for M,N in zip(lists[a,t],lists[a,t+1]):
            for v in M:
                assert belongs(clean(a,t+1,v),N),(m,b,c,a,t,v,N)
                issues['marks on structure']+=1
        for mode,s in enumerate((m,b,c)):
            for M,N in zip(lists[a,t],lists[1-a,t+s]):
                for v in M:
                    z=transform(a,t,mode,v)
                    assert belongs(z,N),(m,b,c,a,t,mode,v,z,N)
                    issues['marks on crossings']+=1
            signs=({1,2},{1+a},{1})[mode]
            for label in bars[a]:
                if not live(a,t,label):continue
                v={label:1}
                z=transform(a,t,mode,v)
                up=transform(a,t+1,mode,clean(a,t+1,v))
                assert up==clean(1-a,t+s+1,z),(m,b,c,a,t,mode,label,z,up)
                ret=transform(1-a,t+s,mode,z)
                signs={u for u in signs if clean(a,t+2*s,{label:u})==ret}
                assert signs,(m,b,c,a,t,mode,label,ret)
                issues['basis naturality and return']+=1
    return dict(scale=m,mid=b,last=c,tests=issues)
if __name__=='__main__':
    print(json.dumps([test(*z) for z in [(3,4,7),(3,4,8),(4,6,11),(5,8,14),(6,8,16),(6,9,17),(6,10,17)]],indent=2))
