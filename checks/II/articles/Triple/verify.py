"""Independent exact finite checks of the two-channel marked-subspace construction.
All times are multiplied by m. No homotopy or formalization claim follows from the checks.
"""
from itertools import product
from pathlib import Path
from functools import lru_cache
import json

def check(m):
    k=6*m
    labels = ('L','R') + tuple(f'{j}{i}' for j in ('p','n') for i in range(k+1))
    chains = {j: ('L',)+tuple(f'{j}{i}' for i in range(k+1))+('R',) for j in ('p','n')}
    times=[dict(L=(0,8*m),R=(10*m,18*m)) for _ in (0,1)]
    # x_i and y_i shifted by m in opposite directions
    for X in (0,1):
        for i in range(k+1):
            for j in ('p','n'):
                start = 4*m+i+(X if j=='p' else 1-X)*m
                times[X][f'{j}{i}']=(start,start+2*m)
    @lru_cache(maxsize=None)
    def active(X,t):
        return set(i for i in labels if times[X][i][0]<=t<times[X][i][1])
    @lru_cache(maxsize=None)
    def marks(X,t):
        live=active(X,t)
        ans=[{i:1} if i in live else {} for i in labels]
        for j in ('p','n'):
            for a,b in zip(chains[j],chains[j][1:]):
                if max(times[X][a][0],times[X][b][0])>t:
                    ans.append({})
                else:
                    minus= (X==0 and j=='n' and b=='R')
                    ans.append({i:v for i,v in ((a,1),(b,-1 if minus else 1)) if i in live})
        return ans
    def mul(V,z):
        return {i:v*z for i,v in V.items() if v*z}
    def filt(V,L):
        return {i:v for i,v in V.items() if i in L}
    def comp(F,G):
        return {i: x*G[i] for i,x in F.items() if i in G}
    stats={}
    for lag in sorted({m,3*m-1}):
        short=(lag==m)
        def f(X,t):
            keep=active(X,t)&active(1-X,t+lag)
            S={i:1 for i in keep if i[0]!=('n' if X==0 else 'p')}
            if X==1:
                b='R' if short else f'n{k}'
                if b in S: S[b]=-1
            return S
        rows=0
        for X in (0,1):
            for t in range(-1,19*m+2):
                F=f(X,t)
                assert filt(F,active(1-X,t+lag+1))==filt(f(X,t+1),active(X,t)),(X,t,lag)
                ret=comp(F,f(1-X,t+lag))
                actual={i:1 for i in active(X,t)&active(X,t+2*lag)}
                assert ret==actual or (short and ret==mul(actual,-1)),(X,t,ret,actual)
                for U,W in zip(marks(X,t),marks(1-X,t+lag)):
                    V=comp(U,F)
                    assert not V or V==W or V==mul(W,-1),(X,t,lag,U,V,W)
                    rows+=1
                for U,W in zip(marks(X,t),marks(X,t+1)):
                    V=filt(U,active(X,t+1))
                    assert not V or V==W or V==mul(W,-1),(X,t,U,V,W)
                    rows+=1
        stats[lag]=rows
    # Reconstruct all forced relations among diagonal restrictions at integer delays.
    # Once shift is integer, the active sets and image marks are constant on lattice cells.
    # A directed edge i -> j of ratio x means lambda_j=x lambda_i.
    for s in range(m,3*m-1):
        ratios=[]
        for X in (0,1):
            edges={i:[] for i in labels}
            for t in range(0,10*m+1):
                assert t+2*s<19*m
                for U,W in zip(marks(X,t),marks(1-X,t+s)):
                    if len(U)==2 and set(U)==set(W):
                        i,j=U
                        x=U[i]*U[j]*W[i]*W[j]
                        edges[i].append((j,x))
                        edges[j].append((i,x))
            values={'L':1}
            todo=['L']
            while todo:
                i=todo.pop()
                for j,x in edges[i]:
                    y=x*values[i]
                    if j not in values:
                        values[j]=y
                        todo.append(j)
                    else:
                        assert values[j]==y
            ratios.append(values['R'])
        assert ratios==[1,-1],(m,s,ratios)
        assert not [(x,y) for x,y in product(range(3),repeat=2) if x*y%3==1 and x*y*ratios[0]*ratios[1]%3==1]
    return dict(m=m, labels=len(labels), marks=len(marks(0,0)), upper_and_structure_tests=stats,
                excluded_integer_delays=list(range(m,3*m-1)), sharp_integer_delay=3*m-1)

if __name__=='__main__':
    report=[check(i) for i in (1,2,3,4,5,7,10,15)]
    target=Path(__file__).with_name('verified.json')
    if not target.exists():
        target.write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
    assert json.loads(target.read_text(encoding='utf8'))==json.loads(json.dumps(report))
    print('passed',len(report),'tests',sum(sum(r['upper_and_structure_tests'].values()) for r in report))
