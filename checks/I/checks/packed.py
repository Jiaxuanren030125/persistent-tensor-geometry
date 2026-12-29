from pathlib import Path
import json,sys,itertools
from fractions import Fraction as F
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'lab'));sys.dont_write_bytecode=True
from metric import *
from two_slices import symbolic_verify,le
def test():
    T=pack(example);m=len(T);D=diameter_param(example);r=3*m+1
    top=tuple(1<<i for i in range(2*r))
    assert [[distance(a,b) for b in T]for a in T]==example
    def fibre(p,t,n):
        acts=[(j,min(p[0]-n*x,p[1]-n*y))for j in range(m+5)for x,y in [anchor(m,D,j)] if p[0]>=n*x and p[1]>=n*y]
        if not acts:return ()
        if len(acts)>1 or acts[0][1]>=D*n:return top
        j,s=acts[0]
        if j==0:return top[:r]
        if j==1:return top[r:]
        if j==2:return tuple(top[i]|top[i+r] for i in range(r))
        if j==3:return tuple(top[i]|(top[i+r+1] if i+1<r else 0) for i in range(r))
        if j==4:return tuple(top[i]|(top[i+r-1] if i>0 else 0) for i in range(r))
        return tuple(top[i+1]|top[1+m+j-5+i]for i in range(m) if t[j-5][i]*n<=s)
    results=[]
    for i in range(m):
        data=probe(m,D,i);symbolic_verify(data);n=data['denominator'];S=data['source'];Q=data['target']
        def bitrows(v):
            return sum(1<<(2*r*a) for a,q in enumerate(Q) if le(v,q))
        basis={}
        def add(x):
            while x:
                j=x.bit_length()-1
                if j not in basis:basis[j]=x;return
                x^=basis[j]
        for v in S:
            B=fibre(v,T[0],n)
            for s in (-5,0,5):
                for t in T:assert fibre([x+n*s for x in v],t,n)==B
            rows=bitrows(v)
            for x in B:add(x*rows)
        for q in Q:
            B=fibre(q,T[0],n)
            for s in (-5,0,5):
                for t in T:assert fibre([x+n*s for x in q],t,n)==B
        fixed=basis.copy();tot=0
        for t in T:
            for j in range(m):
                for epsilon,s in [(0,x) for x in range(6)]+[(F(5,2),F(5,2)+x)for x in range(6)]:
                    v=variable(m,D,j,s,n);rows=bitrows(v);assert rows==sum(1<<(2*r*k) for k in range(len(data['outputs'])))
                    basis=fixed.copy()
                    for x in fibre([x-epsilon*n for x in v],t,n):add(x*rows)
                    assert len(basis)-len(fixed)==int(t[j][i]<=s-epsilon)
                    tot+=1
        results.append(dict(slot=i,sources=len(S)+1,targets=len(Q),fixed_rank=len(fixed),actual_unweighted_bit_tests=tot))
    return results
if __name__=='__main__':
    res=test();f=Path(__file__).with_suffix('.json')
    if '--write' in sys.argv:f.write_text(json.dumps(res,indent=2)+'\n',encoding='utf8')
    else:assert res==json.loads(f.read_text(encoding='utf8'))
    print(res)
