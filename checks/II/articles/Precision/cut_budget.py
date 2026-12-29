"""Exact Pareto profile for one tetrahedral reading with auxiliary integer cuts.
Run python -B cut_budget.py from the article directory.  Uses the audited
integer-interval enclosures in ../../threads/05/verify.py.  No output writes.
"""
import sys
from pathlib import Path
from itertools import combinations, combinations_with_replacement
from math import prod

sys.path.insert(0, str(Path(__file__).resolve().parents[2]/"threads"/"05"))
from verify import centers, COLORS, PAIRS, OUT


def encode(sites):
    cuts=[tuple(i for i,(j,k) in enumerate(PAIRS) if (mask>>j ^ mask>>k)&1) for mask in range(1,8)]
    # Each sum of two cut ranks <=162, so the seven bytes add without carry.
    rank=[0]+[sum(prod(label[i] for i in cut) << (8*l) for l,cut in enumerate(cuts))
               for label in COLORS[1:]]
    return sorted((sites[i]+sites[j],rank[i]+rank[j])
        for i,j in combinations_with_replacement(range(len(COLORS)),2))


def search(rows,active):
    last={}
    mask=sum(255 << (8*(j-1)) for j in active)
    gap=1000*OUT
    for x,r in rows:
        key=r&mask
        prev=last.get(key)
        if prev is not None and x-prev<gap:gap=x-prev
        last[key]=x
    return gap


def main():
    rows=encode(centers(-1,6))
    assert len(rows)==266815
    print("one tetrahedron A, plus indicated cuts; q, p, masks and minimum gap")
    for q in range(8):
        score,mask=max((search(rows,active),active) for active in combinations(range(1,8),q))
        low,high=score-4,score+4
        assert low>0
        p=0
        while low*(1<<p)<=2*OUT:p+=1
        assert high*(1<<(p-1))<=2*OUT
        assert p==(31,27,23,17,15,12,12,12)[q]
        if q==5:
            assert mask==(2,4,5,6,7)
        print(q,p,mask,(low*10**18//OUT,-((-high*10**18)//OUT)),flush=True)


if __name__=="__main__":
    if not __debug__:raise SystemExit("enable assertions")
    main()
