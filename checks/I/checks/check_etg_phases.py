"""Check sign tensor coefficients and the finite phase decomposition in ETG.md.
This is a finite exact calculation, not a computation of any ETG spectral point.
"""
from itertools import combinations_with_replacement, product
from collections import Counter
from functools import reduce
from operator import mul
import json


def require(test, msg):
    if not test:
        raise AssertionError(msg)


def tri_sign(b):
    n = 6
    d = [(i, j) for i, j in combinations_with_replacement(range(n), 2)]
    p = [0]*3 + [1]*3
    phases = p + [(-p[i]-p[j])%4 for i,j in d]
    mask = {}
    for i,j in product(range(n),repeat=2):
        triple = (i,j,n+d.index((min(i,j),max(i,j))))
        for s in range(3):
            mask[triple[s:]+triple[:s]]=1
    for r,s,t in product(range(2), repeat=3):
        if (r+s+t)%2==0:
            mask[3*r,1+3*s,2+3*t]=b**((r+s+t)//2)
    return phases,mask


def cubic_residual():
    # For a determinant trilinear form on two components, independently
    # construct the centroid over a prime field via linear elimination.
    def alt(b):
        phases,t = tri_sign(b)
        ans = Counter()
        for (i,j,k),v in t.items():
            if max(i,j,k)<6:
                for a,c,d in [(i,j,k),(j,k,i),(k,i,j)]:
                    ans[a,c,d]+=v
                    ans[c,a,d]-=v
        return ans

    def solve(matrix,p):
        width = len(matrix[0])
        r = 0
        pivots = []
        for j in range(width):
            i = next((i for i in range(r,len(matrix)) if matrix[i][j]%p),None)
            if i is None:
                continue
            pivots.append(j)
            matrix[r],matrix[i]=matrix[i],matrix[r]
            inv = pow(matrix[r][j],-1,p)
            matrix[r]=[(x*inv)%p for x in matrix[r]]
            for k in range(len(matrix)):
                if k==r or matrix[k][j]%p==0:
                    continue
                a=matrix[k][j]
                matrix[k]=[(x-a*y)%p for x,y in zip(matrix[k],matrix[r])]
            r+=1
        vecs=[]
        for j in range(width):
            if j in pivots:
                continue
            v=[0]*width
            v[j]=1
            for i,k in enumerate(pivots):
                v[k]=(-matrix[i][j])%p
            vecs.append(v)
        return vecs

    def count(omega,p):
        rows=[]
        for i,j,k in product(range(6),repeat=3):
            for slot in (1,2):
                row=[0]*108
                for c in range(6):
                    row[6*c+i]=omega[c,j,k]
                    if slot==1:
                        row[36+6*c+j]=-omega[i,c,k]
                    else:
                        row[72+6*c+k]=-omega[i,j,c]
                rows.append(row)
        v,w=solve(rows,p)
        num=0
        for a,b in product(range(p),repeat=2):
            x=[(a*c+b*d)%p for c,d in zip(v,w)]
            if all((sum(x[h+6*i+j]*x[h+6*j+k] for j in range(6))-x[h+6*i+k])%p==0
                   for h,i,k in product((0,36,72),range(6),range(6))):
                num+=1
        return num
    report={}
    for p in (3,5,7,11,13,17,19):
        numbers=[count(alt(b),p) for b in (1,-1)]
        require(numbers==[4,4 if p%4==1 else 2],"arithmetic centroid")
        report[p]=numbers
    return report


def phase_check():
    phase,plus=tri_sign(1)
    _,minus=tri_sign(-1)
    require(len(plus)==len(minus)==112 and plus.keys()==minus.keys(),"mask dimensions")
    require(all((minus[t]-plus[t])%2==0 for t in plus),"mod 2")
    # Exact check for all terms in the first three powers, by aggregating
    # coefficients with identical phase data and identical target sign.
    types=Counter((tuple(phase[j] for j in idx),minus[idx]) for idx in plus)
    result={}
    for power in range(1,5):
        total=0
        residues=set()
        for choices in product(types,repeat=power):
            idx=tuple(sum(t[0][i] for t in choices)%4 for i in range(3))
            sign=reduce(mul,[t[1] for t in choices],1)
            require(sum(idx)%2==0 and sign==(-1)**(sum(idx)//2),"phase projection")
            total+=reduce(mul,[types[t] for t in choices],1)
            residues.add(idx)
        require(total==112**power and len(residues)<=32,"phase term count")
        result[power]={"support_size":total,"projectors":len(residues)}
    return result


if __name__=="__main__":
    print(json.dumps({"phase_checks":phase_check(),"centroid_idempotents":cubic_residual()},indent=2))
