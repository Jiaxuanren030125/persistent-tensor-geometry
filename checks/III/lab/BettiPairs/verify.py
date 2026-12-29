"""Check the signed-Betti examples using list matchings over exact integers."""
from itertools import product

def cost(a,b):
    return max(abs(x-y) for x,y in zip(a,b))

def match(A,B,h):
    edges=[[j for j,b in enumerate(B) if cost(a,b)<=h] for a in A]
    mate={}
    def grow(i,seen):
        for j in edges[i]:
            if j in seen:continue
            seen.add(j)
            if j not in mate or grow(mate[j],seen):
                mate[j]=i
                return True
        return False
    return all(grow(i,set()) for i in range(len(A)))

def counts(A,x,y):
    return sum(a<=x and b<=y for a,b in A)

def test(h,X,Y):
    # All changes of either side of the shifted count inequalities.
    axes=[sorted({p[i]-z for p in X+Y for z in (0,h)}) for i in range(2)]
    return all(counts(A,x,y)<=counts(B,x+h,y+h) for x,y in product(*axes) for A,B in ((X,Y),(Y,X)))

def betti(A,R):
    plus=list(A)+[(R,R)]*len(A)
    minus=[(a,R) for a,b in A]+[(R,b) for a,b in A]
    return plus,minus

for m in range(1,36):
    L=2*m+3
    X=[(0,0)]+[(2*i,-L) for i in range(1,m)]
    Y=[(2*m-1,0)]+[(2*i-1,-L) for i in range(1,m)]
    assert test(1,X,Y) and not test(0,X,Y)
    target=2*m-1
    assert match(X,Y,target) and not match(X,Y,target-1)
    A,C=betti(X,3*L)
    B,D=betti(Y,3*L)
    assert match(A+D,B+C,target) and not match(A+D,B+C,target-1)
print('Signed Betti bounds passed for 35 free and 35 bounded pairs.')
