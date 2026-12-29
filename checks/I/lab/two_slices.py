"""Compiler for the two *disjoint* multirank slices in ContinuumRanks.tex.

Input grades are integer grid coordinates. Output microcoordinates are integers
with a common positive physical denominator. They lie in the right-continuous
pullback of this grid. Uses no third-party libraries.
"""
from pathlib import Path
import sys,json,argparse

def check(ok,*why):
    if not ok: raise ValueError(*why)
def le(p,q):return all(x<=y for x,y in zip(p,q))

def compile_slices(inputs,outputs,coeff):
    """Return two lists of different points and an explicit pivot list.

    For a grid diagram M,
    rank(M[S -> T]) - sum_p dim(M[p]) over pivot_grades with multiplicities
    is the rank of (coeff[j][i] M[inputs[i],outputs[j]]).
    """
    ni=len(inputs);no=len(outputs);d=len(inputs[0])
    check(ni>0 and no>0 and d>=2)
    check(all(len(z)==d and all(isinstance(x,int) for x in z) for z in inputs+outputs))
    check(len(coeff)==no and all(len(r)==ni and all(isinstance(x,int) for x in r) for r in coeff))
    check(all(c==0 or le(inputs[i],outputs[j]) for j,row in enumerate(coeff)
              for i,c in enumerate(row)))
    k=max(abs(c) for row in coeff for c in row)
    w=4*k+8;h=w*(ni+no+2);a=8*h;scale=a*(ni+no+2)
    def shift(z,i):return tuple(scale*x+(i+1)*a for x in z)
    s=[shift(v,i) for i,v in enumerate(inputs)]
    t=[shift(v,ni+j) for j,v in enumerate(outputs)]
    row=sorted(range(ni),key=lambda i:s[i][1])
    col=sorted(range(no),key=lambda j:t[j][0])
    px=[];aux=[];targets=[];labels=[]
    # The auxiliary source in a variable pair and its total-sum target.
    for i,(x,y,*rest) in enumerate(s):
        px.append((x,y-h,*rest))
        aux.append((x,y+h,*rest))
        targets.append((x+h,y+2*h,*rest));labels.append(['sum',i])
    for ri,i in enumerate(row):
        for cj,j in enumerate(col):
            c=coeff[j][i]
            if not c:continue
            x=t[j][0];y=s[i][1]
            extra=tuple((u+v)//2 for u,v in zip(s[i][2:],t[j][2:]))
            wing=(ri+1)*w*(1 if c>0 else -1)
            slot=(cj+1)*w
            # A small antichain inside one wing, with one target per member.
            for r in range(abs(c)):
                u=x+wing+2*r;v=y+slot-2*r
                aux.append((u,v,*extra));targets.append((u+1,v+1,*extra))
                labels.append(['copy',i,j,r])
            # One compensating column, on the opposite side of the target.
            aux.append((x-wing,y+slot+2,*extra))
            targets.append((x+2*h,y+2*h,*extra));labels.append(['balance',i,j])
    S=px+aux;T=t+targets
    check(len(set(S+T))==len(S)+len(T),'not pairwise disjoint')
    check(all(le(v,u) for v,u in zip(aux,targets)))
    grade=lambda x:tuple(u//scale for u in x)
    check([grade(p) for p in px]==list(map(tuple,inputs)))
    check([grade(p) for p in t]==list(map(tuple,outputs)))
    check(all(grade(s)==grade(t) for s,t in zip(aux,targets)))
    return dict(denominator=scale,source=S,target=T,
                pivot_grades=[grade(x) for x in aux],pivots=labels,inputs=inputs,outputs=outputs,coeff=coeff)

def symbolic_verify(data):
    """Reduce the scalar incidence matrix at units over Z.

    Check that every elimination path is an ordered sequence of actual
    logical grades. This makes the scalar computation valid simultaneously
    for arbitrary commutative diagrams on the grid.
    """
    n=len(data['inputs']);m=len(data['outputs'])
    S,T=data['source'],data['target']
    denom=data['denominator']
    s=[tuple(x//denom for x in v) for v in S]
    t=[tuple(x//denom for x in v) for v in T]
    A=[{j:1 for j,p in enumerate(S) if le(p,q)} for q in T]
    size=len(S)-n
    # Diagonal grade blocks are [[I,0],[ones,1]] (or [1] for a variable).
    order=sorted(range(size),key=lambda i:(sum(s[n+i]),s[n+i],i))
    for k in order:
        u=n+k;v=m+k
        check(s[u]==t[v] and A[v].get(u,0)==1,'pivot',k,A[v])
        for i,line in enumerate(A):
            if i==v:continue
            b=line.get(u,0)
            if b:
                check(le(t[v],t[i]),'non-functorial row operation',t[v],t[i])
                for j,x in A[v].items():
                    w=line.get(j,0)-b*x
                    if w:line[j]=w
                    else:line.pop(j,None)
    for i in range(m):
        check(A[i]=={j:v for j,v in enumerate(data['coeff'][i]) if v},'Schur complement',i,A[i],data['coeff'][i])
    return dict(inputs=n,outputs=m,auxiliary=size,source_points=len(S),target_points=len(T))
STAR=dict(inputs=[[0,0],[0,0]],outputs=[[0,2],[1,1],[2,0]],coeff=[[1,0],[0,1],[1,1]])
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--input',type=Path,help='JSON with integer inputs, outputs, coeff. Default: the three kernels.')
    ap.add_argument('--save',type=Path,help='Optional path for the resulting two slices.')
    opt=ap.parse_args()
    data=compile_slices(**(json.loads(opt.input.read_text(encoding='utf-8-sig')) if opt.input else STAR))
    print(symbolic_verify(data))
    if opt.save:opt.save.write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
