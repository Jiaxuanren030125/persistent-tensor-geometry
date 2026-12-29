"""Exact test of two disjoint unweighted multirank slices on dense grids."""
import sys, itertools, json,random
from pathlib import Path
base=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base/'lab'));sys.dont_write_bytecode=True
from two_slices import compile_slices,symbolic_verify,le,STAR,check
def arank(mat,p):
    M=[row[:] for row in mat]
    n=0
    for j in range(len(M[0])):
        k=next((i for i in range(n,len(M)) if M[i][j]%p),None)
        if k is None:continue
        M[n],M[k]=M[k],M[n]
        M[n]=[x*pow(M[n][j],-1,p)%p for x in M[n]]
        for i in range(n+1,len(M)):
            if M[i][j]%p:M[i]=[(x-M[i][j]*y)%p for x,y in zip(M[i],M[n])]
        n+=1
    return n
def direct_demo():
    D=compile_slices(**STAR)
    check(json.loads((base/'samples'/'two-slices.json').read_text(encoding='utf8'))==json.loads(json.dumps(D)))
    # The three-arm rectangle diagram keeps four classes if no peak is reached.
    cases=[]
    for p in (2,3,5,7,101):
        seen=[]
        for last in [0,1]:
            def cell(q):
                v=tuple(c//D['denominator'] for c in q)
                hit=[i for i,a in enumerate(STAR['outputs']) if le(a,v)]
                if not hit:return [0,1,2,3]
                if len(hit)>=2:return [0,0,0,0]
                return [[0,0,1,2],[1,0,0,2],[[0,1,0,2],[1,2,0,0]][last]][hit[0]]
            def matrix(s,t):
                a,b=cell(s),cell(t)
                if not le(s,t):return [[0]*len(set(a)) for _ in set(b)]
                return [[int(b[a.index(j)]==i) for j in sorted(set(a))] for i in sorted(set(b))]
            A=[]
            for t in D['target']:
                mats=[matrix(s,t) for s in D['source']]
                A.extend([list(itertools.chain.from_iterable(row)) for row in zip(*mats)])
            extra=sum(len(set(cell(v))) for v in D['source'][2:])
            observed=arank(A,p);seen.append([observed,extra,observed-extra])
            check(observed-extra==7+last)
        cases.append(dict(prime=p,triangle=seen[0],path=seen[1]))
    return cases
def test():
    rng=random.Random(80122);count=0;size=0
    for d in (2,3,4,5):
        for k in range(160):
            n=rng.randrange(1,6);m=rng.randrange(1,6)
            xs=[[rng.randrange(-2,2) for j in range(d)] for i in range(n)]
            ys=[[rng.randrange(-1,3) for j in range(d)] for i in range(m)]
            if k%4==0:xs=[[-2]*d]*n;ys=[[-2]*d]*m
            C=[[rng.randrange(-6,7) if le(x,y) else 0 for x in xs] for y in ys]
            r=symbolic_verify(compile_slices(xs,ys,C))
            size=max(size,r['auxiliary']);count+=1
    for z in itertools.product(range(-2,3),repeat=4):
        D=compile_slices([[0,0],[0,0]],[[1,2],[2,1]],[list(z[:2]),list(z[2:])])
        symbolic_verify(D);count+=1
    return dict(integer_schur_tests=count,largest_auxiliary_dimension=size,star=direct_demo())
if __name__=='__main__':
    rpt=test();f=Path(__file__).with_suffix('.json')
    if '--write' in sys.argv:f.write_text(json.dumps(rpt,indent=2)+'\n',encoding='utf8')
    else:check(rpt==json.loads(f.read_text(encoding='utf8')))
    print(rpt)
