"""Independent finite test for the collision-free graph encoding of REPORT section 9.
All linear tests on this toy family use exact rational arithmetic.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, count
from math import gcd
import json


def merge(row, j, d):
    x = row.get(j,0)+d
    if x:
        row[j] = x
    elif j in row:
        del row[j]


def push(piv,row,save=True):
    row = dict(row)
    while row:
        z = max(row)
        if z not in piv:
            if save:
                f = row[z]
                piv[z] = {i: Fraction(c,f) for i,c in row.items()}
            return True
        f = row[z]
        for i,c in piv[z].items():
            merge(row,i,-f*c)
    return False


class Graph:
    def __init__(self,a,b):
        self.a=a
        self.b=b
        self.period=a*b
        self.t=[]
        self.mark=[]
        self.mod=[]
        self.bases=[]
        self.edges={}
        self.val=[]
        self.gens={}
        self.rel=[]
        self.pairs={}
        self.typecount=0
        self.arch=[]
        self.fulltri=None

    def nodes(self, mod, mark):
        first=len(self.t)
        typ=self.typecount
        self.typecount+=1
        self.bases.append(first)
        self.t.extend([typ]*mod)
        self.mod.extend([mod]*mod)
        self.mark.extend([mark]*mod)
        return [first+i%mod for i in range(self.period)]

    def edge(self,x,y,start=None):
        key=tuple(sorted((x,y)))
        typ=tuple(sorted((self.t[x],self.t[y])))
        assert typ[0]!=typ[1]
        assert self.pairs.setdefault(typ,start is None)==(start is None)
        if key in self.edges:
            assert start is None and self.edges[key][0]<0
            return None
        i=-1 if start is None else len(self.val)
        self.edges[key]=(i,x,y)
        if i>=0:
            self.val.append((start,max(self.mark[x],self.mark[y])))
        return i

    def variable(self,label,mark,moving,start):
        x=self.nodes(self.a if moving else 1,mark)
        y=self.nodes(self.b if moving else 1,mark)
        for t in range(self.period if moving else 1):
            j=self.edge(x[t],y[t],start(t))
            self.gens[label,t]=(x[t],y[t],j)

    def strip(self,old,new,mark,moving,offset,p,start):
        if moving:
            seq=[self.nodes(self.a if j%2==0 else self.b,mark) for j in range(2,6)]
        else:
            seq=[self.nodes(p,mark) for j in range(2,6)]
        for t in range(p):
            x,y,_=self.gens[old,(t+offset)%self.period if moving else 0]
            v=[x,y]+[q[t] for q in seq]+list(new[t])
            for i in range(6):
                self.edge(v[i],v[i+2])
            for i in range(1,6):
                self.edge(v[i],v[i+1],start(t))

    def event(self,xname,ix,yname,iy,rhs,moving,mark,start):
        # x-y=rhs, x is the negative occurrence in the oriented triangle.
        p=self.period if moving else 1
        n=self.a if moving else 1
        U=self.nodes(n,mark)
        V=self.nodes(self.b if moving else 1,mark)
        W=self.nodes(n,mark)
        if rhs is None:
            for t in range(n):
                self.edge(W[t],U[t])
        else:
            t0=self.val[self.gens[rhs,0][2]][0]
            for t in range(n):
                self.edge(W[t],U[t],t0)
            self.strip(rhs,list(zip(W,U)),mark,False,0,n,lambda t:t0)
        for t in range(p):
            self.edge(W[t],V[t],start(t))
            self.edge(U[t],V[t],start(t) if yname is not None else None)
            eq={}
            merge(eq,self.gens[xname,(t+ix)%p][2],1)
            if yname is not None:
                merge(eq,self.gens[yname,(t+iy)%p][2],-1)
            if rhs is not None:
                merge(eq,self.gens[rhs,0][2],-1)
            self.rel.append(((start(t),mark),eq))
        self.strip(xname,list(zip(W,V)),mark,moving,ix,p,start)
        if yname is not None:
            self.strip(yname,list(zip(U,V)),mark,moving,iy,p,start)

    def baseline(self):
        self.principals=len(self.t)
        def extra():
            v=len(self.t)
            self.t.append(-1)
            self.mark.append(-1)
            return v
        def aux(x,y):
            self.edges[tuple(sorted((x,y)))]=(-1,x,y)
        root=extra()
        hubs=defaultdict(list)
        for (u,v),zero in self.pairs.items():
            if zero:
                h=extra()
                hubs[u].append(h)
                hubs[v].append(h)
                aux(root,h)
        for v in range(self.principals):
            c=extra()
            aux(root,c)
            aux(c,v)
            for h in hubs[self.t[v]]:
                aux(c,h)
                aux(v,h)
        adj=defaultdict(set)
        for u,v in self.edges:
            adj[u].add(v)
            adj[v].add(u)
        self.tri=[]
        ntri=0
        for (u,v) in self.edges:
            for w in adj[u].intersection(adj[v]):
                if w<=v:
                    continue
                ntri+=1
                row={}
                for x,y in [(u,v),(v,w),(w,u)]:
                    k,z,_=self.edges[tuple(sorted((x,y)))]
                    if k>=0:
                        row[k]=1 if z==x else -1
                if row:
                    # Every vertex of a triangle containing a variable edge
                    # is in the union of its variable edges in these gadgets,
                    # except a zero pair at a single-variable death.
                    grade=(max(self.val[k][0] for k in row),
                           max(self.mark[u],self.mark[v],self.mark[w]))
                    self.tri.append((grade,row))
        self.fulltri=ntri

    def check(self,t,m):
        live=lambda a:a[0]<=t and a[1]<=m
        g={k for x,y,k in self.gens.values() if live(self.val[k])}
        b={k for k,x in enumerate(self.val) if live(x)}
        sub={}
        tgt={}
        for level,row in self.rel:
            if live(level):
                assert set(row)<=g
                push(sub,row)
        for level,row in self.tri:
            if live(level):
                assert set(row)<=b
                push(tgt,row)
        d=len(g)-len(sub)
        assert len(b)-len(tgt)==d, (t,m,d,len(b),len(tgt))
        for row in sub.values():
            assert not push(tgt,row,False)
        for k in g:
            push(tgt,{k:1})
        assert len(tgt)==len(b)
        return d


def run(a,b):
    assert gcd(a,b)==1
    G=Graph(a,b)
    G.variable('a',0,False,lambda t:0)
    G.variable('b',1,False,lambda t:0)
    G.variable('x',0,True,lambda t:t%2)
    G.variable('y',1,True,lambda t:t%3)
    G.event('x',1,'x',0,'a',True,0,lambda t:2+t%5)
    G.event('y',0,'x',-1,None,True,1,lambda t:4+t%4)
    G.event('y',1,'x',0,'b',True,1,lambda t:5+t%5)
    G.event('x',0,None,0,None,True,0,lambda t:7+t%6)
    G.event('a',0,'b',0,None,False,1,lambda t:6)
    G.event('b',0,None,0,None,False,1,lambda t:9)
    G.baseline()
    dims={}
    for m in [0,1]:
        dims[m]=[G.check(t,m) for t in range(13)]
    return dict(a=a,b=b,period=G.period,vertex_types=G.typecount,
                principal_vertices=G.principals,all_vertices=len(G.t),edges=len(G.edges),
                all_triangles=G.fulltri,triangles_with_variable_edges=len(G.tri),
                variables=len(G.gens),relations=len(G.rel),rank_curves=dims)


if __name__=='__main__':
    print(json.dumps([run(2,3),run(3,4),run(4,5)],indent=2))
