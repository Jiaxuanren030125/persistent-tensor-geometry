"""Exercise the incidence-to-persistence compiler on integral and finite rings."""
from pathlib import Path
import sys,random,json,math
from itertools import product
base=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base/'lab'))
sys.dont_write_bytecode=True
from incidence import Incidence,EXAMPLE,solutions,red,inverse,from_json,require,eye

def support(mat):
    return [sum((x!=0)<<i for i,x in enumerate(col)) for col in zip(*mat)]
def subset_test(obj,G,H,delta):
    # For a shift <4 only single-anchor points can impose constraints.
    # It is enough to test each coordinate at its own entry time.
    maps=[support(G),support(H)]
    for M,N in obj['arms']:
        for s,t,cols in [(M,N,maps[0]),(N,M,maps[1])]:
            mask={j:sum((int(b)<=j+delta)<<i for i,b in enumerate(t)) for j in range(4)}
            if any(v&~mask[int(a)] for a,v in zip(s,cols)):return False
    return True
def permscaled(M,rows,cols,m):
    return [[red(rows[i]*x*inverse(cols[j],m),m) for j,x in enumerate(r)] for i,r in enumerate(M)]
def padded(G):
    r=len(G)
    return [row+[0]*r for row in G]+[[0]*r+row for row in eye(r)]

def report():
    rng=random.Random(20261229)
    examples=[EXAMPLE,
              dict(inputs=['x','y'],gates=[['a','sub','x','y'],['p','mul','x','a']],zeros=['p']),
              dict(inputs=['x'],gates=[['a','mul','x','x'],['p','sub','a','x']],zeros=['p'])]
    count=0; assigned=0; mats=0; measured=0
    table={}
    for v,C in enumerate(examples):
        raw=Incidence(C)
        for balanced in (False,True):
            obj=raw.export(balanced)
            if v==0 and balanced:
                saved=json.loads((base/'samples'/'incidence-balanced.json').read_text())
                require(saved==json.loads(json.dumps(obj)))
            for i,pair in enumerate(obj['arms']):
                if balanced:require(sorted(pair[0])==sorted(pair[1]))
                for j,times in enumerate(pair):
                    for t in range(4):
                        parsed=from_json(obj,(4*i+t,4*(obj['h']-i-1)+t),j)
                        require(parsed==tuple(k for k,a in enumerate(times) if int(a)<=t))
                        measured+=1
            I=eye(obj['rank'])
            require(not subset_test(obj,I,I,2.99))
            require(subset_test(obj,I,I,3))
        for m in [2,3,4,5,6,7,8,9,10,13,15,16,25]:
            root=list(solutions(C,m));table[str(v)+','+str(m)]=len(root)
            if v==0:require(len(root)==sum((i*i+1)%m==0 for i in range(m)))
            units=[i for i in range(1,m) if math.gcd(i,m)==1]
            count+=1
            for point in root:
                model=Incidence(C,point,m)
                G,H=model.canonical()
                require(model.recover(G,H)==tuple(point))
                assigned+=1
                rr=model.r
                for k in range(2):
                    a=[rng.choice(units) for _ in range(rr)]
                    b=[rng.choice(units) for _ in range(rr)]
                    g=permscaled(G,a,b,m)
                    h=permscaled(H,b,a,m)
                    require(model.recover(g,h)==tuple(point))
                    mats+=1
                if point==root[0]:
                    require(subset_test(raw.export(),G,H,1))
                    require(subset_test(raw.export(True),padded(G),padded(H),1))
                    require(not subset_test(raw.export(True),padded(G),padded(H),.99))
    for point in [(-7,-7),(0,314159),(-42,-42)]:
        A=Incidence(examples[1],point,0)
        require(A.recover(*A.canonical())==point)
    return dict(rings_and_circuits=count,solutions=assigned,rescaled_witnesses=mats,
                activation_checks=measured,integer_witnesses=3,normalized_counts=table)
if __name__=='__main__':
    ans=report()
    target=Path(__file__).with_suffix('.json')
    if '--write' in sys.argv:target.write_text(json.dumps(ans,indent=2)+'\n')
    else:require(json.loads(target.read_text())==ans)
    print(ans)
