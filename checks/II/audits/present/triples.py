"""Check the four-grade reduction on every tripartite instance of order one or two."""
from collections import defaultdict
from itertools import product
from pathlib import Path
import json,sys

def blocks(a):
    d=defaultdict(list)
    for i,v in enumerate(a):d[v].append(i)
    return list(d.values())

def forest(b):
    return [(u[0],x) for u in b for x in u[1:]]

def closure(n,edges):
    parents=list(range(n))
    def root(x):
        while x!=parents[x]:x=parents[x]
        return x
    for x,y in edges:
        a,b=root(x),root(y)
        assert a!=b
        parents[a]=b
    return set(tuple(v) for v in blocks([root(i) for i in range(n)]))

def check(p,q):
    n=len(p)
    pairs=list(zip(p,q))
    shared=blocks(pairs)
    reps=[g[0] for g in shared]
    pc=blocks([p[i] for i in reps]);qc=blocks([q[i] for i in reps])
    common=forest(shared)
    onlyp=[(reps[i],reps[j]) for i,j in forest(pc)]
    onlyq=[(reps[i],reps[j]) for i,j in forest(qc)]
    assert closure(n,common+onlyp)==set(map(tuple,blocks(p)))
    assert closure(n,common+onlyq)==set(map(tuple,blocks(q)))
    joined=closure(n,common+onlyp+onlyq)
    top=forest([[x[0] for x in joined]])
    assert len(closure(n,common+onlyp+onlyq+top))==1
    d=len(onlyp)+len(onlyq)
    assert d==len(set(p))+len(set(q))-2*len(joined)
    return d

def maximum_matching(n,edges):
    return max(len(f) for mask in range(1<<len(edges))
               for f in [[e for i,e in enumerate(edges) if mask>>i&1]]
               if len(set(w for e in f for w in e))==3*len(f))

def main():
    counts=[]
    for n in (1,2):
        universe=list(product(range(n),range(n,2*n),range(2*n,3*n)))
        num=vals=perfect=0
        for mask in range(1,1<<len(universe)):
            edges=[e for i,e in enumerate(universe) if mask>>i&1]
            labels=[x for e in edges for x in e]
            if set(labels)!=set(range(3*n)):continue
            m=len(edges)
            mu=maximum_matching(n,edges)
            slots=[[i for i,x in enumerate(labels) if x==v] for v in range(3*n)]
            q=[i//3 for i in range(len(labels))]+[m]
            opt=10**9
            for choices in product(*slots):
                p=[-1]*len(q)
                for v,i in enumerate(choices):p[i]=v
                opt=min(opt,check(p,q))
                vals+=1
            assert opt==3*n+m-2*mu
            num+=1;perfect+=int(mu==n)
        counts.append(dict(order=n,instances=num,perfect=perfect,tag_assignments=vals))
    return counts

if __name__=='__main__':
    values=main()
    dest=Path(__file__).with_suffix('.json')
    data=json.dumps(values,indent=2)+'\n'
    if '--write' in sys.argv:dest.write_text(data,encoding='utf8')
    else:assert json.loads(dest.read_text(encoding='utf8'))==values
    print(data)
