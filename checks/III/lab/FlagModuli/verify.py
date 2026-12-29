"""Count normalized planar extremizers in small fields using their consecutive minors."""
from itertools import product

def nonsingular(matrix,p):
    n=len(matrix)
    a=[list(row) for row in matrix]
    for i in range(n):
        pivot=next((j for j in range(i,n) if a[j][i]%p),None)
        if pivot is None:return False
        a[pivot],a[i]=a[i],a[pivot]
        s=pow(a[i][i]%p,-1,p)
        for j in range(i+1,n):
            c=a[j][i]*s%p
            if c:
                a[j]=[(u-c*v)%p for u,v in zip(a[j],a[i])]
    return True

def good(mat,p):
    g=len(mat); m=len(mat[0])
    # Complement rows consist of an initial block and a final block.
    for k in range(1,m+1):
        for i in range(k+1):
            rows=mat[:i]+mat[i+g-k:]
            for j in range(m-k+1):
                if not nonsingular(tuple(r[j:j+k] for r in rows),p):return False
    return True

def candidates(m,p,odd):
    if odd:
        for a in product(range(p),repeat=m*(m-1)):
            yield ((1,)*m,)+tuple(a[i*m:i*m+m] for i in range(m-1))
        return
    for a in product(range(p),repeat=(m-1)**2):
        first=((1,)*m,)+tuple(a[i*m:i*m+m] for i in range(m-2))
        last=tuple(-sum(row[j] for row in first)%p for j in range(m-1))+(a[-1],)
        yield first+(last,)

def odd_image(mat,p):
    m=len(mat)
    return (mat[0],)+tuple(tuple((mat[i][j]-mat[i-1][j])%p for j in range(m)) for i in range(1,m))+(tuple(-v%p for v in mat[-1]),)

def count(m,p):
    even=[a for a in candidates(m,p,False) if good(a,p)]
    assert p-2<=len(even)<=(p-2)**((m-1)**2)
    assert p!=3 or len(even)==1
    if m in [2,3]:assert len(even)==(p-2)**((m-1)**2)
    odd=set()
    for a in even:
        for s in product(range(1,p),repeat=m-1):
            mat=tuple(tuple(u*t%p for u in row) for row,t in zip(a,(1,)+s))
            z=odd_image(mat,p)
            assert good(z,p)
            assert z not in odd
            odd.add(z)
    assert len(odd)==(p-1)**(m-1)*len(even)
    if p**(m*(m-1))<=20000:
        all_odd=set()
        for a in candidates(m,p,True):
            z=odd_image(a,p)
            if good(z,p):all_odd.add(z)
        assert all_odd==odd
    print('m,q',m,p,'even',len(even),'odd',len(odd))

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions')
    for p,m in [(3,2),(3,3),(3,4),(5,2),(5,3),(7,2)]:
        count(m,p)
    print('PASS extremal classes')
