"""From a small polynomial circuit to two biparameter persistence modules.

This is the coordinate-upset construction of Arithmetic.tex. Point and line
coordinates are always homogeneous triples. Unknown entries may be zero.
No search over matrices or factoring of polynomials is used.

Example
    python lab/incidence.py --example --modulus 5 --solution 2

Run with --help for input and output options. Positive moduli >= 2 specify
Z/mZ. Use 0 for Z when verifying a supplied solution only.
"""
from dataclasses import dataclass
from itertools import product
from math import gcd
from pathlib import Path
import argparse, json

EXAMPLE = {
    "inputs": ["x"], "gates": [["sq","mul","x","x"],["out","add","sq","1"]],
    "zeros": ["out"]
}

def require(b,*msg):
    if not b:raise ValueError(*msg)
def red(x,m):return x%m if m else x
def inverse(x,m):
    require(gcd(x,m)==1,'expected a unit',x,m)
    return pow(x,-1,m) if m else x
def vec(n,i):return [int(i==j) for j in range(n)]
def eye(n):return [vec(n,i) for i in range(n)]
def tr(A):return [list(x) for x in zip(*A)]
def mm(A,B,m=0):
    require(len(A[0])==len(B),'nonconforming matrices')
    columns=tr(B)
    return [[red(sum(x*y for x,y in zip(row,col)),m) for col in columns] for row in A]
def arithmetic(C,values,m):
    require(m==0 or m>=2,'bad modulus')
    require(len(set(C['inputs'])|{'0','1'})==len(C['inputs'])+2,'duplicate or reserved input')
    require(len(values)==len(C['inputs']),'wrong number of inputs')
    v={'0':0,'1':1}
    v.update((k,red(a,m)) for k,a in zip(C['inputs'],values))
    for z,g,a,b in C['gates']:
        require(g in ('add','mul','sub') and a in v and b in v and z not in v,'bad gate',z,g,a,b)
        v[z]=red({'mul':v[a]*v[b],'add':v[a]+v[b],'sub':v[a]-v[b]}[g],m)
    return v
def solutions(C,m):
    require(m>=2,'Enumeration is only implemented for finite residue rings.')
    for vals in product(range(m),repeat=len(C['inputs'])):
        v=arithmetic(C,vals,m)
        if all(v[k]==0 for k in C['zeros']):yield vals

@dataclass(frozen=True)
class Name:
    caption:str
    point:bool
    pivot:int
    zeros:tuple
    value:tuple

class Incidence:
    def __init__(self,C,values=None,m=0):
        self.circuit=C;self.labels=[];self.required=set()
        self.m=m;self.vals=arithmetic(C,values if values is not None else [0]*len(C['inputs']),m)
        v=self.vals
        def new(n,is_point,pivot,zeros,value):
            i=len(self.labels);require(pivot not in zeros and value[pivot]==1,'pivot')
            self.labels.append(Name(n,is_point,pivot,tuple(sorted(set(zeros))),tuple(red(a,m) for a in value)))
            self.required.add((i,i));return i
        def point(n,value,pivot=2,zeros=()):return new(n,True,pivot,zeros,value)
        def line(n,value,pivot=0,zeros=()):return new(n,False,pivot,zeros,value)
        def on(a,b):
            require(self.labels[a].point and not self.labels[b].point)
            self.required.add((a,b))
        for j in range(3):
            for l in range(2):point('marker-%d-%d'%(j,l),vec(3,j),j,tuple(i for i in range(3) if i!=j))
        O=point('frame',(1,1,1))
        on(O,line('frame-u',(-1,0,1),2,(1,)))
        on(O,line('frame-v',(0,-1,1),2,(0,)))
        D=line('diagonal',(1,-1,0),0,(2,));I=point('infinite',(1,1,0),0,(2,));on(O,D);on(I,D)
        self.P={};self.vertical={};self.horizontal={}
        for a,x in v.items():
            u=self.P[a]=point('P-'+a,(x,0,1),2,(0,1) if a=='0' or a in C['zeros'] else (1,))
            vertical=self.vertical[a]=line('vertical-'+a,(1,0,-x),0,(1,));on(u,vertical)
            if a=='1':on(O,vertical)
            diagonal=point('Q-'+a,(x,x,1));on(diagonal,vertical);on(diagonal,D)
            horizontal=self.horizontal[a]=line('horizontal-'+a,(0,1,-x),1,(0,));on(diagonal,horizontal)
        require(all(z in v for z in C['zeros']))
        def cross(caption,a,b):
            p=point(caption,(v[a],v[b],1))
            on(p,self.vertical[a]);on(p,self.horizontal[b]);return p
        for i,(z,kind,a,b) in enumerate(C['gates']):
            if kind=='mul':
                f=line('M-'+z,(-v[a],1,0),1,(2,))
                on(cross('in-'+z,'1',a),f)
                on(cross('out-'+z,b,z),f)
            else:
                # z=a-b is a=z+b.
                if kind=='sub':z,a=a,z
                f=line('A-'+str(i),(1,-1,-v[a]))
                on(I,f);on(self.P[a],f);on(cross('sum-'+str(i),z,b),f)
        self.n=len(self.labels);self.r=self.n+3
        self.A0=set();self.B0=set()
        for i,a in enumerate(self.labels):
            for j in range(3):
                if (a.point and j in a.zeros) or (not a.point and j!=a.pivot):self.A0.add((i,j))
                if (not a.point and j in a.zeros) or (a.point and j!=a.pivot):self.B0.add((j,i))
        n=self.n
        self.zero=self.A0|{(i,3+j) for i in range(n) for j in range(n) if i!=j}
        self.zero_inv=self.B0|{(3+i,j) for i,j in self.required}|{
            (i,n+j) for i in range(3) for j in range(3) if i!=j}
    def canonical(self):
        n=self.n;m=self.m
        A=[list(a.value) if a.point else vec(3,a.pivot) for a in self.labels]
        B=tr([vec(3,a.pivot) if a.point else list(a.value) for a in self.labels])
        AB,BA=mm(A,B,m),mm(B,A,m)
        require(all(AB[i][j]==int(i==j) for i,j in self.required),'incidence error')
        def sub(I):return [[red(int(i==j)-v,m) for j,v in enumerate(row)] for i,row in enumerate(I)]
        def neg(row):return [red(-x,m) for x in row]
        G=[r+vec(n,i) for i,r in enumerate(A)]+[s+neg(b) for s,b in zip(sub(BA),B)]
        H=[r+vec(3,i) for i,r in enumerate(B)]+[s+neg(a) for s,a in zip(sub(AB),A)]
        self.validate(G,H);return G,H
    def validate(self,G,H):
        r=self.r;m=self.m
        require(len(G)==len(H)==r and all(len(row)==r for row in G+H))
        require(mm(G,H,m)==eye(r)==mm(H,G,m),'inverse')
        require(all(red(G[i][j],m)==0 for i,j in self.zero),'forbidden entry in G')
        require(all(red(H[i][j],m)==0 for i,j in self.zero_inv),'forbidden inverse entry')
        return True
    def recover(self,G,H):
        """Read normalized free coordinates back from a solution in any endpoint bases."""
        self.validate(G,H)
        m=self.m;row=G[6];u=red(row[0]*inverse(row[2],m),m)
        v=red(row[1]*inverse(row[2],m),m)
        inverse(v,m)
        ans=tuple(red(G[self.P[x]][0]*inverse(G[self.P[x]][2],m)*inverse(u,m),m)
                  for x in self.circuit['inputs'])
        d=arithmetic(self.circuit,ans,m)
        require(all(d[z]==0 for z in self.circuit['zeros']),'not an assignment')
        return ans
    def schedule(self,balanced=False):
        """Each row gives the local entry times of the coordinate vectors."""
        r=self.r;arms=[]
        for reverse,Z in enumerate((self.zero,self.zero_inv)):
            for i,j in sorted(Z):
                m=[0 if l==j else 2 for l in range(r)]
                n=[3 if l==i else 1 for l in range(r)]
                if balanced:m,n=m+sorted(n),n+sorted(m)
                arms.append((n,m) if reverse else (m,n))
        if balanced:
            x=[0]*r+[3]*r
            arms.append((x,x))
            for j in range(r):
                x=[3]*(2*r);x[j+r]=0;arms.append((x,x))
        return arms
    def export(self,balanced=False):
        arms=self.schedule(balanced);h=len(arms)
        return dict(circuit=self.circuit,rank=len(arms[0][0]),coordinates='zero based',
                    anchor_rule='a_i = (4*i, 4*(h-1-i)), 0 <= i < h',
                    activation_rule='No anchor dominated: empty. Two or more: all. Exactly one: activate coordinates whose entry times are <= min(p-a_i).',
                    arms=[[''.join(map(str,u)),''.join(map(str,v))] for u,v in arms],
                    h=h,balanced=balanced,required_zero=sorted(self.zero),required_zero_inverse=sorted(self.zero_inv),
                    incidence_labels=[a.caption for a in self.labels])
def from_json(obj,grade,side=0):
    """Evaluate the support at a grade in O(1) anchor arithmetic plus output size."""
    import math
    x,y=grade;h=obj['h']
    first=max(0,h-1-math.floor(y/4))
    last=min(h-1,math.floor(x/4))
    if first>last:return ()
    if first<last:return tuple(range(obj['rank']))
    t=min(x-4*first,y-4*(h-1-first))
    return tuple(j for j,b in enumerate(obj['arms'][first][side]) if int(b)<=t)
if __name__=='__main__':
    P=argparse.ArgumentParser(description=__doc__)
    S=P.add_mutually_exclusive_group(required=True)
    S.add_argument('--example',action='store_true',help='Use x*x+1 = 0.')
    S.add_argument('--circuit',type=Path,help='JSON with inputs, gates [new, add|mul|sub, left, right], and zeros.')
    P.add_argument('--modulus',type=int,default=5,help='Use Z/m. Zero selects Z with a supplied witness.')
    P.add_argument('--solution',nargs='*',type=int,help='Supply values in input order. Otherwise enumerate finite rings.')
    P.add_argument('--export',type=Path,help='Save the two activation tables as JSON.')
    P.add_argument('--balanced',action='store_true',help='Equal dimensions at each grade. The displayed G,H refer to the first block.')
    a=P.parse_args()
    C=EXAMPLE if a.example else json.loads(a.circuit.read_text(encoding='utf-8-sig'))
    m=a.modulus
    model=Incidence(C)
    if a.export:
        a.export.write_text(json.dumps(model.export(a.balanced),indent=1)+'\n',encoding='utf8')
    if a.solution is None:
        roots=list(solutions(C,m))
        print('Number of normalized solutions:',len(roots))
        print('Interleaving distance over Z/'+str(m)+'Z:',1 if roots else 3)
    else:
        roots=[tuple(a.solution)]
    for point in roots[:1]:
        A=Incidence(C,point,m);G,H=A.canonical()
        print('Checked canonical inverse pair of order',A.r,'with decoded inputs',A.recover(G,H))
