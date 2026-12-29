"""Sparse specification and small exact evaluator for Hardness.tex.

The graph search is exponential. The six-arm specification and the streaming
marker columns require no colouring. Use node labels 0 through vertices-1.
The group period is a power of two, even in the no-wrapping examples.
"""
from pathlib import Path
import json,argparse,itertools
def require(ok,*explanation):
    if not ok:raise ValueError(*explanation)

def cycle(n):
    return dict(vertices=n,edges=[[i,(i+1)%n] for i in range(n)])
def complete(n):
    return dict(vertices=n,edges=list(map(list,itertools.combinations(range(n),2))))

class Flags:
    def __init__(self,c,vertices,edges):
        require(type(c)==int and c>0 and c%2==1,"positive odd c required")
        require(type(vertices)==int and vertices>=2 and bool(edges),"include an edge")
        self.V=vertices
        self.edges=tuple(tuple(e) for e in edges)
        for u,v in self.edges:require(0<=u<vertices and 0<=v<vertices and u!=v,"bad edge",u,v)
        self.c=c;self.g=c+1;self.m=m=3*c;self.h=(m-1)//2
        self.p=p=1<<(4*c*m).bit_length()
        self.b=b=vertices+len(edges);self.r=(b-1).bit_length()+3
        self.dimL=vertices*p+len(edges)*p*p
        self.dimU=self.dimL*self.r
        self.adj=[set() for a in range(vertices)]
        for u,v in self.edges:
            self.adj[u].add(v);self.adj[v].add(u)
        self.anchors=[[(c+2)*j,(c+2)*(5-j)] for j in range(6)]
    def allowed(self,i,e):
        return {d%self.m for d in range(-i,i+1) if d%2==e}
    def mask(self,i,e):
        # A column (block,a,b), using b=0 at a vertex.
        r=range(-i*self.h,i*self.h+1);D=self.allowed(i,e)
        for v in range(self.V):
            for a in r:yield (v,a,0)
        for j in range(self.V,self.b):
            for a in r:
                for b in r:
                    if (b-a)%self.m in D:yield (j,a,b)
    def rows(self,coord):
        # Terms of the constraint matrix R, named rows and signs.
        j,a,b=coord;p=self.p
        if j<self.V:
            for t,edge in enumerate(self.edges):
                for q,v in enumerate(edge):
                    if v==j:yield ((0,t,q,a%p),-1)
        else:
            yield ((0,j-self.V,0,a%p),1)
            yield ((0,j-self.V,1,b%p),1)
        if j==0:
            for t in range(1,self.b):yield ((1,t),-1)
        else:yield ((1,j),1)
    def index(self,j,a,b=0):
        p=self.p
        if j<self.V:return j*p+a%p
        return self.V*p+(j-self.V)*p*p+(a%p)*p+b%p
    def base(self):
        for j in range(self.b):
            for a in range(self.p):
                for b in range(self.p if j>=self.V else 1):yield (j,a,b)
    def diagonal(self,s,j,a,b):
        # one-based slot s
        if s==1:return None
        if s<=self.r-2:return self.index(j,a,b) if j & (1<<(s-2)) else None
        if s==self.r-1:return self.index(j,a+1,b)
        return self.index(j,a,b+1)
    def marker(self,t):
        """Nonzero row indices of each column (all coefficients are one)."""
        require(1<=t<=5)
        for s in range(1,self.r+1):
            for j,a,b in self.base():
                i=(s-1)*self.dimL+self.index(j,a,b)
                if t==1:yield (i,)
                if t==2:yield (i+self.dimU,)
                if t==3:yield (i,i+self.dimU)
                if t==4:yield (i,i+self.dimU+self.dimL) if s<self.r else (i,)
                if t==5:
                    pos=[i]
                    if s>1:pos.append(i+self.dimU-self.dimL)
                    k=self.diagonal(s,j,a,b)
                    if k is not None:pos.append(self.dimU+(s-1)*self.dimL+k)
                    yield tuple(pos)
    def components(self):
        unseen=set(range(self.V));cnt=0
        while unseen:
            todo=[unseen.pop()];cnt+=1
            while todo:
                take=unseen & self.adj[todo.pop()]
                unseen-=take;todo+=list(take)
        return cnt
    def wdim(self,i,e):
        if i==0:return int(not e)
        if i==1 and e==0:return 1+(self.m-1)*self.components()
        z=i*self.h;L=2*z+1;D=self.allowed(i,e)
        allowed=sum((b-a)%self.m in D for a in range(-z,z+1) for b in range(-z,z+1))
        return 1+self.V*(L-1)+len(self.edges)*(allowed-2*L+1)
    def possible(self,j):
        # Standard backtracking with global translation fixing colour zero.
        D=self.allowed(j,1);m=self.m
        x={}
        def ext():
            if len(x)==self.V:return [x[i] for i in range(self.V)]
            i=max((u for u in range(self.V) if u not in x),
                  key=lambda v:(len(self.adj[v]&x.keys()),len(self.adj[v]),-v))
            known=[x[v] for v in self.adj[i] if v in x]
            for w in range(m if known else 1):
                if all((w-z)%m in D for z in known):
                    x[i]=w;res=ext()
                    if res is not None:return res
                    del x[i]
            return None
        res=ext()
        return None if res is None else [((a+self.h)%m)-self.h for a in res]
    def spec(self,solve=True):
        out=dict(c=self.c,cycle=self.m,period=self.p,threshold=self.g,anchors=self.anchors,
                 vertices=self.V,edges=self.edges,slots=self.r,dimL=self.dimL,dimU=self.dimU,
                 terminal=2*self.dimU,
                 flags=[dict(i=i,even=self.wdim(i,0),odd=self.wdim(i,1)) for i in range(self.c+1)])
        if solve:
            w=None
            for j in range(1,self.c+1,2):
                w=self.possible(j)
                if w is not None:break
            result=self.g if w is None else j
            out.update(distance_by_theorem=result,short_labels=w,pruning_distance_by_theorem="1/2",
                       noise_distance_F2_by_theorem=min(2*result,self.g+1))
        return out

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--c',type=int,default=3)
    ap.add_argument('--input',type=Path,help='JSON graph containing vertices and edges')
    ap.add_argument('--save',type=Path)
    ap.add_argument('--spec-only',action='store_true')
    opt=ap.parse_args()
    graphs={'input':json.loads(opt.input.read_text(encoding='utf8'))} if opt.input else {
        'cycle':cycle(3*opt.c),'triangle':cycle(3),'complete4':complete(4)}
    data={key:Flags(opt.c,**v).spec(not opt.spec_only) for key,v in graphs.items()}
    js=json.dumps(data,indent=2)+'\n'
    if opt.save:opt.save.write_text(js,encoding='utf8')
    for key,r in data.items():print(key,r.get("distance_by_theorem"),r.get("short_labels"),r['terminal'])
