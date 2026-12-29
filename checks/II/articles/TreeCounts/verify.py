"""Finite checks for the tree comparison paper. Python 3.12, no external packages.
The general tensor contraction engine and the asymptotic bounds are not tested.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations, combinations, product
from math import factorial, prod, comb
from random import Random
import json

counts=Counter()
rng=Random(378121)

def tree_dist(parent, lengths=None):
    D=[[0]]
    if lengths is None: lengths=[1]*len(parent)
    for p,h in zip(parent,lengths):
        col=[row[p]+h for row in D]
        for i,row in enumerate(D):row.append(col[i])
        D.append(col+[0])
    return D

def hair(parent,spine):
    # The spine vertices occupy consecutive indices at the beginning.
    labels=[(i,0)for i in range(spine)]
    for v in range(spine,len(parent)+1):
        a,b=labels[parent[v-1]]
        labels.append((a,b+1))
    return labels,tree_dist(parent)

def cost(M,N,per):
    return max([0]+[abs(M[i][j]-N[per[i]][per[j]])for i,j in combinations(range(len(M)),2)])

def exact_hist(M,N):
    return Counter(cost(M,N,p)for p in permutations(range(len(M))))

def weighted():
    # The recurrence stores only one pair of tips per node, even
    # if the tree has zero edges and many labels at a node.
    for _ in range(550):
        n=rng.randint(2,33)
        trees=[]
        for _side in range(2):
            v=rng.randint(1,n+5)
            P=[rng.randrange(i)for i in range(1,v)]
            M=tree_dist(P,[rng.randint(0,9)for i in P])
            trees.append((P,M,rng.choices(range(v),k=n)))
        for F,T in (trees,trees[::-1]):
            par,dx,x=F;_,dy,y=T
            parts=[[((i,),[i],0)for i,t in enumerate(x) if t==u]for u in range(len(dx))]
            for u in range(len(dx)-1,-1,-1):
                score=lambda a,b:dy[y[a]][y[b]]-dx[u][x[a]]-dx[u][x[b]]
                while len(parts[u])>=2:
                    E,V,s=parts[u].pop();A,B,t=parts[u].pop()
                    xbest=max(score(i,j)for i in E for j in A)
                    bst=max(dy[y[i]][y[j]]-dx[x[i]][x[j]]for i in V for j in B)
                    assert xbest==bst
                    C=V+B
                    pair=max(combinations(E+A,2),key=lambda e:score(*e))
                    assert score(*pair)==max(score(i,j)for i,j in combinations(C,2))
                    for a in range(len(dy)):
                        w=lambda i:dy[y[i]][a]-dx[u][x[i]]
                        assert max(map(w,C))==max(map(w,pair))
                    parts[u].append((pair,C,max(s,t,bst)))
                    counts['tree_merges']+=1
                if u and parts[u]:parts[par[u-1]].append(parts[u][0])
            answer=max([0]+[dy[y[i]][y[j]]-dx[x[i]][x[j]]for i,j in combinations(range(n),2)])
            assert parts[0][0][2]==answer
            counts['one_sided_trees']+=1

def pot_all(M,other,D):
    n=len(M)
    for V in product(range(n+1),repeat=n):
        if all(abs(V[i]-V[j])<=M[i][j] for i,j in combinations(range(n),2)):
            yield V

def sinks(M,V):
    return tuple(i for i,v in enumerate(V)if all(V[j]<=v for j,l in enumerate(M[i]) if l==1))

def valid_one(M,oth,values,budget,per):
    return all(oth[y][0]+oth[y][1]<=values[i]<=oth[y][0]-oth[y][1]+budget
               for i,y in enumerate(per))

def canonical():
    # Enumerate all Lipschitz potentials and all allowed inclusion-exclusion flags.
    # n=4 leaves room for nontrivial two-step hairs.
    examples=[hair([0,1,2],4),hair([0,0,0],1),hair([0,1,1],2),hair([0,1,2],2)]
    for (X,M),(Y,N) in product(examples,repeat=2):
        for D in range(2*max(v for _,v in X+Y),7):
            for A,B in [(M,Y),(N,X)]:
                potentials=list(pot_all(A,B,D))
                for P in permutations(range(len(M))):
                    chosen=tuple(max(B[P[j]][0]+B[P[j]][1]-A[i][j]
                             for j in range(len(P)))for i in range(len(P)))
                    eligible=valid_one(A,B,chosen,D,P)
                    survives=[]
                    for V in potentials:
                        if not valid_one(A,B,V,D,P): continue
                        peaks=sinks(A,V)
                        free=[i for i in peaks if V[i]>sum(B[P[i]])]
                        s=sum((-1)**sum(flags)for flags in product(range(2),repeat=len(free)))
                        assert s in (0,1)
                        if s:survives.append(V)
                        counts['potential_flags']+=2**len(free)
                    assert survives==([chosen] if eligible else [])
                    counts['canonical_permutations']+=1

def permanent(R,C,ok):
    assert len(R)==len(C)
    return sum(all(ok(a,b)for a,b in zip(R,p))for p in permutations(C))

def allocated(A,B,V,U,D,f,g,blocksize,separate):
    """Group all permutations by the proposed block quotas, then compute their
    multiplicities independently. Include full, joint and both arrow orientations.
    The random block naming is independent of a crossing permutation.
    """
    n=len(A)
    X=[(x//blocksize,x,a,V[i],f[i]) for i,(x,a)in enumerate(A)]
    Y=[(y//blocksize,y,b,U[i],g[i]) for i,(y,b)in enumerate(B)]
    left=sorted(set(X));right=sorted(set(Y))
    def testv(i,j):return i[3]+j[2]-D<=j[1]<=i[3]-j[2]-i[4]
    def testu(i,j):return j[3]+i[2]-D<=i[1]<=j[3]-i[2]-j[4]
    def ok(i,j):return testv(i,j) and testu(i,j)
    cls={}
    for p,q in product(set(i[0] for i in left),set(j[0]for j in right)):
        L=[i for i in left if i[0]==p];R=[j for j in right if j[0]==q]
        a=all(testv(i,j)for i,j in product(L,R))
        b=all(testu(i,j)for i,j in product(L,R))
        kind='F' if a and b else ('L' if b else ('R' if a else 'J'))
        if rng.random()<0.1:kind="J"
        cls[p,q]=kind
    flags=Counter()
    for P in permutations(range(n)):
        if not all(ok(X[i],Y[j])for i,j in enumerate(P)):continue
        Astate,Bstate,full=Counter(),Counter(),Counter()
        for a,b in enumerate(P):
            i,j=X[a],Y[b];p,q=i[0],j[0]
            t=cls[p,q]
            counts["channel_"+t]+=1
            if t=='F':
                Astate[i,'F']+=1;Bstate[j,'F']+=1;full[p,q]+=1
            elif t=='L':
                height=j[2] if separate else -1
                Astate[i,('L',q,height)]+=1;Bstate[j,('in',height)]+=1
            elif t=='R':
                height=i[2] if separate else -1
                Bstate[j,('R',p,height)]+=1;Astate[i,('in',height)]+=1
            else:
                Astate[i,('J',q)]+=1;Bstate[j,('J',p)]+=1
        flags[tuple(frozenset(c.items()) for c in (Astate,Bstate,full))]+=1
    for key,actual in flags.items():
        x,y,full=map(dict,key)
        val=prod(factorial(z) for z in Counter(X).values())*prod(factorial(z) for z in Counter(Y).values())
        val//=prod(factorial(z)for z in list(x.values())+list(y.values()))
        fm=Counter();gm=Counter()
        for (p,q),v in full.items():fm[p]+=v;gm[q]+=v
        val*=prod(factorial(z)for z in list(fm.values())+list(gm.values()))//prod(factorial(z)for z in full.values())
        send=defaultdict(list);receive=defaultdict(list)
        for side,tbl in enumerate((x,y)):
            for (i,channel),c in tbl.items():
                if channel=='F':continue
                if channel[0]=='J':
                    octets=(i[0],channel[1]) if not side else (channel[1],i[0])
                    (send if not side else receive)['J',*octets]+=[i]*c
                elif channel[0]=='in':
                    receive['in',side,i[0],channel[1]]+=[i]*c
                else:
                    send['in',1-side,channel[1],channel[2]]+=[(i[3],i[4],i[0])]*c
        assert set(send)==set(receive)
        for code,rows in send.items():
            if code[0]=='J':
                val*=permanent(rows,receive[code],ok)
            else:
                def fits(a,b):
                    return a[0]+b[2]-D<=b[1]<=a[0]-b[2]-a[1]
                val*=permanent(rows,receive[code],fits)
                if len(set(r[2]for r in rows))>1:counts["multi_sender_pools"]+=1
        assert val==actual
        counts["quota_tables"]+=1
        if not separate:counts['height_pooled_tables']+=1
        counts["quota_verified_permutations"]+=actual
    return sum(flags.values())

def test_pools():
    for _ in range(165):
        n=rng.randint(3,7)
        trees=[]
        for _side in range(2):
            m=rng.randint(1,n)
            trees.append(hair(list(range(m-1))+[rng.randrange(i) for i in range(m,n)],m))
        (X,M),(Y,N)=trees
        h=max(a for _,a in X+Y)
        D=max(2*h,rng.randint(2,n+2))
        P=list(range(n));rng.shuffle(P)
        def env(M,A,P):
            V=[max(sum(A[P[j]])-M[i][j] for j in range(n)) for i in range(n)]
            e=[int(i in sinks(M,V) and rng.random()<0.12) for i in range(n)]
            return V,e
        V,f=env(M,Y,P);U,g=env(N,X,[P.index(i) for i in range(n)])
        if rng.random()<0.3:
            if rng.random()<0.5:V=[n]*n;f=[0]*n
            else:U=[n]*n;g=[0]*n
            D=max(D,n)
        size=rng.choice([1,1,2,3])
        a=allocated(X,Y,V,U,D,f,g,size,True)
        b=allocated(X,Y,V,U,D,f,g,size,False)
        assert a==b
    assert all(counts['channel_'+x]>0 for x in 'FLRJ')
    assert counts['multi_sender_pools']>0

def exact_digits():
    # Test signed factorial weights whose final answer exceeds the working modulus.
    for n in (20,64,128,512,1024,2048):
        bits=(12*(n+1)-1).bit_length();Q=1<<bits
        mass=[n//3,n//4,n-n//3-n//4]
        choices=[(1,1,1),(1,-2,3),(1,2,3)]
        result=[0]*(n+1)
        E=3;P=E+3*((n+1)*Q-1).bit_length()+3
        target=0
        for signs in choices:
            vec=[factorial(m)*s for m,s in zip(mass,signs)]
            target+=prod(vec)
            polynomial=[1]
            for z in vec:
                a=abs(z);digits=[]
                while a:
                    digits.append((a%Q)*(1 if z>0 else -1));a//=Q
                q=[0]*(len(digits)+len(polynomial)-1)
                for i,v in enumerate(polynomial):
                    for j,w in enumerate(digits):q[i+j]+=v*w
                polynomial=q
            assert len(polynomial)<=n+1
            for i,v in enumerate(polynomial):result[i]=(result[i]+v)%(1<<P)
        answer=0
        for v in reversed(result):
            if v>=1<<(P-1):v-=1<<P
            answer=answer*Q+v
        assert target==answer
        counts['signed_polynomial_instances']+=1

def matrix_sum(A,B,top):
    r,s=len(A),len(B)
    return [row+[top]*s for row in A]+[[top]*r+row for row in B]
def hier(j):
    A=[[0 if x==y else 2 if (x//2==y//2) else 4 for x in range(4)]for y in range(4)]
    B=[[0 if x==y else 2 if (x<3 and y<3) else 4 for x in range(4)]for y in range(4)]
    for i in range(j):
        t=6+4*i
        AA=matrix_sum(A,A,t);BB=matrix_sum(B,B,t);AB=matrix_sum(A,B,t)
        A,B=matrix_sum(AA,BB,t+2),matrix_sum(AB,AB,t+2)
    return A,B
def combined(j):
    A,B=hier(j)
    H=2*j+2
    s=2*H+1;C=4*H*s+4*H+4;R=10*C
    out=[]
    for x,y in [(A,B),(B,A)]:
        t=matrix_sum(x,[[z*s for z in row]for row in y],C)
        n=len(t);D=[[z+2*R if z else 0 for z in row]+[3*R//2]for row in t]+[[3*R//2]*n+[0]]
        out.append(D)
    return out
def decks():
    X,Y=combined(0)
    histX=exact_hist(X,X);histY=exact_hist(Y,Y)
    assert histX[0]==histY[0]==48
    assert sum(t for d,t in histX.items() if d<=4)==144
    assert sum(t for d,t in histY.items() if d<=4)==192
    counts["nine_label_assignments"]+=sum(histX.values())+sum(histY.values())
    U,V=combined(1)
    def triple(M):
        return Counter(tuple(sorted([M[i][j],M[j][k],M[i][k]]))
                       for i,j,k in combinations(range(len(M)),3))
    assert triple(U)==triple(V)
    counts["triple_cards"]+=2*sum(triple(U).values())
    # Small example marking every vertex of each tree.
    X=tree_dist([0,0,0,1,2,4,1,2])
    Y=tree_dist([0,0,0,1,2,0,3,4])
    assert sorted(t for r in X for t in r)==sorted(t for r in Y for t in r)
    hh=[exact_hist(T,T) for T in (X,Y)]
    assert hh[0][0]==hh[1][0]==2
    assert [sum(v for k,v in h.items() if k<=1) for h in hh]==[42,38]
    counts['unit_tree_assignments']+=sum(map(lambda h:sum(h.values()),hh))
    return [dict(sorted(h.items()))for h in hh]
if __name__=="__main__":
    weighted()
    canonical()
    test_pools()
    exact_digits()
    data=decks()
    print(json.dumps(dict(checks=dict(counts),unit_histograms=data),sort_keys=True,indent=2))
