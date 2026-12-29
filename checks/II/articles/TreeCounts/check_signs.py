"""Compare the signed local-permanent sum against direct ground truth.
This is a small exhaustive calculation and does not run an external tensor engine.
"""
from itertools import combinations,product,permutations
from collections import Counter,defaultdict
from functools import lru_cache
from verify import hair,cost,sinks
import json

metrics=Counter()
def tables(X,Y,D):
    n=len(X[0]); labels,matrix=X
    # Compute potentials on actual vertices, then sum signs over type histograms.
    cnt=Counter()
    for V in product(range(n+2),repeat=n):
        if not all(abs(V[i]-V[j])<=matrix[i][j]for i,j in combinations(range(n),2)):continue
        if any(not any(y+h<=v<=y-h+D for y,h in Y[0]) for v in V):continue
        mask=sinks(matrix,V)
        for bits in product(range(2),repeat=len(mask)):
            e=[0]*n
            for i,b in zip(mask,bits):e[i]=b
            if any(not any(y+h+e[i]<=v<=y-h+D for y,h in Y[0]) for i,v in enumerate(V)):continue
            signature=tuple(sorted((x,h,V[i],e[i])for i,(x,h) in enumerate(labels)))
            cnt[signature]+=(-1)**sum(bits)
            metrics["raw_potentials_with_flags"]+=1
    return cnt

def permanent(X,Y,D):
    n=len(X)
    out=[]
    for x,h,v,e in X:
        row=0
        for j,(y,k,u,g) in enumerate(Y):
            if y+k+e<=v<=y-k+D and x+h+g<=u<=x-h+D:row|=1<<j
        if not row:return 0
        out.append(row)
    @lru_cache(None)
    def run(mask):
        if mask==0:return 1
        m=out[mask.bit_count()-1]&mask
        ans=0
        while m:
            bit=m&-m
            ans+=run(mask^bit)
            m^=bit
        return ans
    return run((1<<n)-1)

def run():
    A=[hair([0,1,2],4),hair([0,0,0],1),hair([0,1,1],2),hair([0,1,2],2)]
    for X,Y in product(A,repeat=2):
        h=max(v for _,v in X[0]+Y[0])
        for D in range(2*h,7):
            gt=sum(cost(X[1],Y[1],P)<=D for P in permutations(range(len(X[0]))))
            a=tables(X,Y,D);b=tables(Y,X,D)
            w=0
            n=len(X[0])
            def masks(records,other,reverse):
                out=Counter()
                for x,c in records.items():
                    mask=sum(1<<(i+j*n if reverse else j+i*n)
                           for i,(_,_,v,e) in enumerate(x)
                           for j,(y,k) in enumerate(sorted(other[0]))
                           if y+k+e<=v<=y-k+D)
                    out[mask]+=c
                return {k:v for k,v in out.items() if v}
            ma=masks(a,Y,False);mb=masks(b,X,True)
            perms=[sum(1<<(i*n+t) for i,t in enumerate(p))for p in permutations(range(n))]
            @lru_cache(None)
            def per(mask):
                return sum((mask&t)==t for t in perms)
            metrics['raw_table_pairs']+=len(a)*len(b)
            for x,c in ma.items():
                for y,d in mb.items():
                    z=per(x&y)
                    metrics['local_permanents']+=1
                    if c*d*z<0:metrics['negative_products']+=1
                    w+=c*d*z
            assert gt==w
            metrics['comparisons']+=1
            metrics['feasible_bijections']+=w
    assert metrics['negative_products']>0
    return dict(metrics)
if __name__=='__main__':print(json.dumps(run(),indent=2,sort_keys=True))
