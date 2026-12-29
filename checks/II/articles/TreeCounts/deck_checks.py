"""Independent ordinary Vietoris--Rips H0 barcode checks on the hierarchical metrics."""
from verify import combined
from itertools import combinations
from collections import Counter
from math import comb
from fractions import Fraction
import json

def barcode(M,S):
    parent={i:i for i in S}
    def root(i):
        while parent[i]!=i:i=parent[i]
        return i
    intervals=[]
    for d,a,b in sorted((M[a][b],a,b)for a,b in combinations(S,2)):
        x,y=root(a),root(b)
        if x==y:continue
        parent[x]=y
        intervals.append(d)
    return tuple(intervals)
def test():
    out=[]
    for j in range(2):
        X,Y=combined(j);n=len(X);m=2**(j+1)
        for a in range(1,m+1):
            decks=[Counter(barcode(M,S)for S in combinations(range(n),a))for M in (X,Y)]
            d=sum(abs(decks[0][c]-decks[1][c])for c in (set(decks[0])|set(decks[1])))
            assert d==(2**m if a==m else 0)
            out.append(dict(n=n,sample=a,total_cards=2*comb(n,a),L1=d,TV=str(Fraction(d,2*comb(n,a)))))
    print(json.dumps(out,sort_keys=True,indent=2))
if __name__=='__main__':test()
