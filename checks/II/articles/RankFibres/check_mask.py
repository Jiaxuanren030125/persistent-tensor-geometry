"""Independent check of the actual unweighted incidence masks in Article section 8.
Python standard library only. Invoke with python -B check_mask.py.
"""
from verify import rank
from itertools import combinations

def check(m,k):
    D=200000000
    S=D+1000000
    basis=[tuple(int(i==j) for i in range(m)) for j in range(m)]
    V=tuple(1 for _ in range(m))
    marks=[V]+[tuple(1+int(i==j) for i in range(m)) for j in range(m)]
    marks.extend(tuple(1+int(i in (j,0)) for i in range(m)) for j in range(1,m))
    n=len(marks)
    h=n+m
    anchors=[((h-1-i)*S,i*S) for i in range(h)]
    # Variable 0 in the ambient space, all other variables at their marker lines.
    slot=[None]
    for i in range(1,m):slot.extend([0,1+i,1,m+i])
    # x-z, x-sum(u_i+w_i), x-z+u_i+w_i-r_i-s_i.
    rows=[{0:-1},{}]
    for i in range(m-1):
        l=4*i+1
        rows[1][l]=-1; rows[1][l+1]=-1
        rows.append({0:-1,l:1,l+1:1,l+2:-1,l+3:-1})
    def val(p,which):
        x,y=p
        A=[i for i,(a,b) in enumerate(anchors) if a<=x and b<=y]
        if not A:return []
        if len(A)>1:return basis
        i=A[0];a,b=anchors[i]
        t=min(x-a,y-b)
        if t>=D:return basis
        if i<n:return [marks[i]]
        assert i==n and 0<=t<=D//5
        return [basis[which]]
    # Eroded at delta=D/5 from one state and nominal at another.
    H=10*(len(slot)+len(rows)+2)
    dx=100*H
    xy=[((h+2)*S,S+D//2) if j is None else
        (anchors[j][0]+D//2+i*dx,anchors[j][1]+D//2+i*dx)
        for i,j in enumerate(slot)]
    ix={i:pos+1 for pos,i in enumerate(sorted(range(len(slot)),key=lambda i:xy[i][1]))}
    src=[];dst=[];pivots=[]
    for x,y in xy:
        src.extend([(x,y-H),(x,y+H)])
        dst.append((x+H,y+2*H))
        pivots.append((x,y+H))
    final=[]
    for j,row in enumerate(rows,1):
        X=(h+8+j)*S
        Y=(h+8+j)*S
        for i,sgn in row.items():
            f=4*ix[i]*sgn
            y=xy[i][1]
            P=(X+f,y+4*j)
            Q=(X-f,y+4*j+2)
            src.extend([P,Q]);pivots.extend([P,Q])
            dst.extend([(X+f+1,y+4*j+1),(X+2*H,y+2*H)])
        final.append((X,Y))
    src.append(tuple(t+D//5 for t in anchors[n]))
    dst+=final
    assert len(set(src+dst))==len(src)+len(dst)
    results=[]
    for delta,which in [(D//5,0),(0,1)]:
        cols=[]
        for p in src:
            B=val(tuple(t-delta for t in p),which)
            if p!=src[-1]:
                assert B==val(p,which)
            for v in B:
                col={}
                for j,q in enumerate(dst):
                    if p[0]<=q[0] and p[1]<=q[1]:
                        for a,t in enumerate(v):
                            if t:col[j*m+a]=t
                cols.append(col)
        actual=rank(cols,k)
        logical=[]
        for i,j in enumerate(slot):
            for v in (basis if j is None else [marks[j]]):
                logical.append([row.get(i,0)*a for row in rows for a in v])
        logical.append(list(basis[which])*len(rows))
        expected=rank(logical,k)+sum(len(val(p,which)) for p in pivots)
        assert expected==actual,(m,k,which,expected,actual)
        results.append(actual)
    assert results[0]==results[1]+1
    print('m',m,'field size',k,'distinct source and target counts',len(src),len(dst),'ranks',*results)

if __name__=='__main__':
    for m in (3,4,5,6,7):
        for k in (3,5,11):check(m,k)
    print("PASS for these 15 finite patterns.")
