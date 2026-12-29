"""Realize rational metrics in a single fibre of all generalized ranks, Paper 16.
Run without parameters for an example. The binary slice-rank check is separate.
"""
from fractions import Fraction as F
from pathlib import Path
import sys,json,itertools,argparse
sys.path.insert(0,str(Path(__file__).resolve().parent))
from two_slices import compile_slices
example=[[0,3,5],[3,0,4],[5,4,0]]
def pack(d):
    a=[[F(x)for x in row]for row in d];m=len(a)
    if not m or not all(len(z)==m for z in a):raise ValueError('square table required')
    for i,j,k in itertools.product(range(m),repeat=3):
        if a[i][j]!=a[j][i] or (a[i][j]==0)!=(i==j) or a[i][j]>a[i][k]+a[k][j]:
            raise ValueError('not a metric')
    T=[]
    for x in range(m):
        obj=[]
        for row in a:
            v=sorted(row);v.insert(0,v.pop(v.index(row[x])));obj.append(v)
        T.append(obj)
    return T
def distance(t,u):return max(abs(a-b) for x,y in zip(t,u) for a,b in zip(x,y))
def anchor(m,D,j):return ((D+1)*(m+4-j),(D+1)*j)
def diameter_param(d):return 8*(int(max(F(v)for row in d for v in row))+1)
def probe(m,D,i):
    """Two slices before adjoining the variable column. Use zero-based i."""
    r=3*m+1
    steps=[4]*(i+1)+[3]*(r-1)
    sources=[];eq=[]
    def var(a):sources.append(a);return len(sources)-1
    z=[var(a)for a in steps]
    eq.append({z[0]:-1,var(1):1}) # first equation negated, omitted v has coefficient +1
    eq.append({z[-1]:1,var(0):-1})
    for a,b in zip(z,z[1:]):
        w=var(2)
        eq.append({a:1,w:-1,var(0):-1})
        eq.append({b:1,w:-1,var(1):-1})
    C=[[R.get(j,0)+(eq[0].get(j,0) if k else 0) for j in range(len(sources))] for k,R in enumerate(eq)]
    xy=[[x+D//2 for x in anchor(m,D,j)] for j in sources]
    through=(m+8)*(D+1)
    return compile_slices(xy,[[through,through] for _ in eq],C)
def variable(m,D,j,s,den):
    return [den*(x+F(s)) for x in anchor(m,D,5+j)]
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--input',type=Path);p.add_argument('--save',type=Path)
    opt=p.parse_args();d=example if opt.input is None else json.loads(opt.input.read_text(encoding='utf8'))
    T=pack(d);m=len(T);D=diameter_param(d)
    report=dict(terminal=6*m+2,D=D,anchors=[anchor(m,D,i)for i in range(m+5)],
                t=T,distances=[[distance(t,u) for t in T] for u in T])
    txt=json.dumps(report,indent=2,default=str)+'\n'
    if opt.save:opt.save.write_text(txt,encoding='utf8')
    print('Maximum dimension',report['terminal'],'distances',report['distances'])
