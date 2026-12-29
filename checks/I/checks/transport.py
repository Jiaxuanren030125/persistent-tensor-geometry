"""Exact graph, rational-coordinate and doubly stochastic checks for Transport.tex."""
from fractions import Fraction as Q
from itertools import combinations,permutations,product
from pathlib import Path
import sys,random,json,csv
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'lab'));sys.dont_write_bytecode=True
from transport import models,uncut,joint_cost,cost,bij,double_coords,round_coupling,need
def test():
    rng=random.Random(271828)
    graphs=clips=pairchecks=0
    for n in (2,3,4,5):
        E=list(combinations(range(n),2))
        for mask in range(1<<len(E)):
            edges=[uv for j,uv in enumerate(E) if mask>>j&1]
            X,Y=models(n,edges)
            U=10**9
            for bits in product((0,1),repeat=n):
                t=uncut(bits,edges);U=min(t,U)
                need(8*t==cost(X,Y,bij(bits)))
            if n<=3:
                vals=[cost(X,Y,w) for w in permutations(range(len(X)))]
                need(min(vals)==8*U);pairchecks+=len(vals)
            if graphs%9==1 or n<4:
                N=2*n+1
                C=rng.choice((1,8*N));X,Y=models(n,edges,C)
                for k in range(3):
                    cols=[rng.sample(range(N),N) for i in range(k+1)]
                    P=[[Q(sum(c[i]==a for c in cols),k+1) for a in range(N)]for i in range(N)]
                    bits=round_coupling(n,edges,P)
                    for p in (1,2,3):
                        need(8*U<=cost(X,Y,bij(bits),p)<=joint_cost(X,Y,P,p))
                        clips+=1
            graphs+=1
    sample=root/'samples'/'gw-triangle';G=json.loads((sample/'graph.json').read_text())
    for name,M in zip('XY',models(G['vertices'],G['edges'],G['base'])):
        with (sample/(name+'-coordinates.csv')).open() as f:R=[[Q(x) for x in a] for a in csv.reader(f)]
        need(R==[[Q(x,2) for x in row] for row in double_coords(M)])
        with (sample/(name+'-distances.csv')).open() as f:need(M==[list(map(int,a)) for a in csv.reader(f)])
        for i,j in product(range(len(M)),repeat=2):
            need(sum((x-y)**2 for x,y in zip(R[i],R[j]))==M[i][j]**2)
    return dict(simple_graphs=graphs,assignment_bijections=pairchecks,
                couplings_and_powers=clips,triangle_squared_distances=2*7**2)
if __name__=='__main__':
    r=test();path=Path(__file__).with_suffix('.json')
    if '--write' in sys.argv:path.write_text(json.dumps(r,indent=2)+'\n',encoding='utf8')
    else:need(r==json.loads(path.read_text(encoding='utf8')))
    print(r)
