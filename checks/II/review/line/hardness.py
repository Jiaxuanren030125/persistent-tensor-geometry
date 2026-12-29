"""Exercise the proof in REPORT.md, section 7, with independent finite tests.
No third-party dependencies. Each generated target entry has its own index.
"""
from collections import Counter
from itertools import combinations, permutations
from random import Random
import json

def lists(k,triples):
    R=10*k
    M=13*k
    K=6*k+1
    S=5*M
    m=len(triples)
    D=m*S+M+2
    red=sorted(R+sg*i for i in range(1,3*k+1) for sg in (-1,1))
    anchors=[j*S for j in range(m+1) for _ in range(K)]
    blocks=[[j*S+R+sg*i for i in t for sg in (-1,1)] for j,t in enumerate(triples)]
    target=anchors+[v for block in blocks for v in block]
    source=[-r for r in red]+[D]*(len(target)-len(red))
    return M,S,D,source,target,anchors,blocks

def direct(k,triples):
    """Threshold check using capacity of every target position to nearest blue."""
    M,S,D,X,Y,anchors,blocks=lists(k,triples)
    ok=[]
    for cols in combinations(range(len(blocks)),k):
        red=[y for j in cols for y in blocks[j]]
        blue=set(Y).difference(red)
        assert len(red)==len(set(red))
        bounds=sorted((min(abs(y-z) for z in blue),y) for y in red)
        if all(-x<=r for x,(r,_) in zip(X,bounds)):
            ok.append(cols)
    return ok

def cover(k,triples):
    return [p for p in combinations(range(len(triples)),k)
            if len(set().union(*(set(triples[j]) for j in p)))==3*k]

def instances():
    base=list(combinations(range(1,7),3))
    for m in range(2,5):
        for family in combinations(base,m):
            yield (2,family)
    rand=Random(92451)
    for k in range(3,6):
        tri=list(combinations(range(1,3*k+1),3))
        for _ in range(14):
            family=rand.sample(tri,k+3)
            yield k,family
            seq=rand.sample(range(1,3*k+1),3*k)
            family[:k]=[tuple(seq[3*j:3*j+3]) for j in range(k)]
            yield k,family

def check_caterpillar(k,triples,cols):
    """Check every pair of classes, including within-group repeats.
    A type is a tuple of assigned source position, source height,
    target position, target height. Distances between distinct vertices are
    absolute position differences plus the two heights.
    """
    M,S,D,X,Y,anchors,blocks=lists(k,triples)
    N=len(X)
    sx=D+M+1
    P=sx+1
    sy=max(Y)+1
    redtargets=sorted((y-j*S,y) for j in cols for y in blocks[j])
    blue=Counter(Y)
    matching=[]
    for x,(r,y) in zip(X,redtargets):
        assert -x==r and y in blue
        blue[y]-=1
        matching.append((x,y))
    matching.extend((D,y) for y in blue.elements())
    assert Counter(x for x,y in matching)==Counter(X)
    assert Counter(y for x,y in matching)==Counter(Y)
    W=Counter()
    for x,y in matching:W[(x,1,y,1)]+=P
    for x in range(-M,1):W[(x,0,2*M,1)]+=1
    for x in range(D-M,D+1):W[(x,0,4*M,1)]+=1
    for x in range(1,D-M):W[(x,0,x-1,0)]+=1
    assert sum(W.values())==N*P+sx==N*P+sy+2*M+2
    assert Counter(x for x,h,y,l in W if h==0)==Counter(range(-M,D+1))
    assert Counter(y for x,h,y,l in W if l==0)==Counter(range(sy))
    peak=0
    for (x,h,y,l),(u,j,v,t) in combinations(W,2):
        cost=abs(abs(x-u)+h+j-abs(y-v)-l-t)
        peak=max(peak,cost)
    for (_,h,_,l),n in W.items():
        if n>1:assert h==l==1
    assert peak==D
    # Also lift the same matching to distinct integers, deliberately reversing
    # target indices, which is adversarial for same-position clusters.
    c=4*N+1
    A=[c*x+i for i,(x,y) in enumerate(matching)]
    B=[c*y+N-1-i for i,(x,y) in enumerate(matching)]
    assert len(set(A))==len(set(B))==N
    z=max(abs(abs(A[i]-A[j])-abs(B[i]-B[j])) for i,j in combinations(range(N),2))
    assert z<=c*D+2*N
    return dict(k=k,m=len(triples),N=N,D=D,P=P,n=N*P+sx,classes=len(W),peak=peak,distinct_budget=c*D+2*N,distinct_cost=z)

def check_ordinary(k,triples):
    M,S,D,X,Y,anchors,blocks=lists(k,triples)
    end=max(Y)
    R={(x,end) for x in X if x!=D}|{(D,y) for y in Y if y!=end}
    assert {x for x,y in R}==set(X)
    assert {y for x,y in R}==set(Y)
    assert max(abs(abs(x-u)-abs(y-v)) for (x,y),(u,v) in combinations(R,2))<=D

def main():
    yes=no=good=0
    trees={}
    for k,family in instances():
        A=direct(k,family)
        assert A==cover(k,family)
        if A:
            yes+=1
            if k not in trees:trees[k]=check_caterpillar(k,family,A[0])
        else:
            no+=1
            if good<60:
                check_ordinary(k,family)
                good+=1
    # Small direct Hall-robustness check. Expand every given list group,
    # insert fewer than P unstructured copies, then sample permutations.
    rng=Random(16237)
    tests=0
    for n in range(2,7):
        for P in range(2,6):
            for _ in range(40):
                extra=rng.randrange(1,P)
                y=list(range(n*P+extra))
                rng.shuffle(y)
                allowed={(i//P,t//P) for i,t in enumerate(y[:n*P]) if t<n*P}
                assert any(all((i,j) in allowed for i,j in enumerate(perm)) for perm in permutations(range(n)))
                tests+=1
    return dict(yes=yes,no=no,tree_examples=trees,ordinary_no_instances_with_witness=good,blowup_hall=tests)
if __name__=='__main__':
    if not __debug__:raise ValueError("assertions must be enabled")
    print(json.dumps(main(),indent=2))
