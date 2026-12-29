"""Finite checks for the triangular argument, the special comparison,
and horizontal embedding, independent of the endpoint recurrence.
"""
from pathlib import Path
import sys,itertools,json
def req(ok,*where):
    if not ok:raise ArithmeticError(*where)

def triangular(n,p):
    # Scalar unknown rows of an n-by-n lower triangular block matrix.
    # Last row is fixed zero. Preserve every space of periodic sequences.
    var={(i,j):i*(i+1)//2+j for i in range(n-1) for j in range(i+1)}
    basis={};equations=0
    for h in range(1,n):
        for i in range(n-h):
            for res in range(h):
                r={};equations+=1
                for row,sgn in ((i,1),(i+h,-1)):
                    for j in range(res,row+1,h):
                        if row<n-1:r[var[row,j]]=sgn%p
                while r:
                    u=max(r)
                    if u not in basis:
                        inv=pow(r[u],-1,p)
                        basis[u]={x:a*inv%p for x,a in r.items()}
                        break
                    c=r[u]
                    for x,a in basis[u].items():
                        d=(r.get(x,0)-c*a)%p
                        if d:r[x]=d
                        else:r.pop(x,None)
    req(len(basis)==len(var),n,p,len(basis),len(var))
    return equations,len(var)

def transforms():
    # Exercise the special branch with basis vectors in U1,...,Uq,A.
    count=0
    for q in range(8,21):
        for m in range(3,q-1):
            zero=(0,0,0,0)
            for j in range(4*(q-m+1)+2):
                u={h:tuple(int(j==4*(h-m)+i) for i in range(4)) for h in range(m,q+1)}
                a,b=[int(j==4*(q-m+1)+c) for c in range(2)]
                def P(v):return v[:2]+v[2:][::-1]
                def add(x,y):return tuple(a+b for a,b in zip(x,y))
                def sub(x,y):return tuple(a-b for a,b in zip(x,y))
                w={h:P(u[h+1]) for h in range(m-1,q)}
                w[q]=add(w[q-1],sub(P((a,b,a,b)),(a,b,a,b)))
                req(add(w[q],(a,b,a,b))==P(add(u[q],(a,b,a,b))))
                for h in range(m,q+1):
                    req(P(w[h-1])==u[h])
                    for i in range(h+1,q+1):
                        req(P(sub(w[h-1],w[i-1]))==sub(u[h],u[i]))
                count+=1
    return count

def positions(k,m):
    # b=2 unit grid suffices to enumerate all regions, including zero gaps.
    b=2;L=b*(m+3)
    source=list(range(-2,k+2))
    X={i:i*L for i in source};Y={i:-i*L for i in source}
    anchors={('s',i):(X[i],Y[i]) for i in source}
    for i in range(1,k+1):
        for j in range(1,m+1):
            anchors['z',i,j]=(X[i]+(j+1)*b,Y[i]+(m+2-j)*b)
    anchors['v',0]=(X[1],Y[-2])
    for i in range(1,k+1):anchors['v',i]=(X[i+1],Y[i])
    allowed={(u,u) for u in anchors}
    for i in source:
        if i<=0:allowed.add((('s',i),('v',0)))
        elif i==k+1:allowed.add((('s',i),('v',k)))
        else:
            for j in range(1,m+1):allowed.add((('s',i),('z',i,j)))
            for j in (i-1,i):allowed.add((('s',i),('v',j)))
    def label(x,y):
        if not (X[-2]<=x<X[k+1]+L and Y[k+1]<=y<Y[-2]+L):return None
        seen=[i for i in source if X[i]<=x and Y[i]<=y]
        if len(seen)==1:
            i=seen[0]
            if 1<=i<=k:
                active=[j for j in range(1,m+1) if x>=X[i]+(j+1)*b and y>=Y[i]+(m+2-j)*b]
                if len(active)>1:return None
                if active:return ('z',i,active[0])
            return 's',i
        if x<X[1]+b and len([i for i in seen if i<=1])>=2:return 'v',0
        for i in range(1,k+1):
            if X[i+1]<=x<X[i+1]+b and Y[i]<=y<Y[i]+b:return 'v',i
        return None
    for a,(x,y) in anchors.items():req(label(x,y)==a==label(x+1,y+1))
    for a,c in allowed:
        x,y=anchors[a]; xx,yy=anchors[c]
        req(x<=xx and y<=yy)
    # Dynamic scan verifies order convexity of the union of active regions
    # and that every comparable pair in that union is a required pair.
    upper={};count=0
    for x in reversed(range(X[-2],X[k+1]+L)):
        for y in reversed(range(Y[k+1],Y[-2]+L)):
            a=label(x,y)
            incoming=upper.get((x+1,y),set())|upper.get((x,y+1),set())
            if a is not None:
                req(None not in incoming,(x,y),a,incoming)
                req(all((a,w) in allowed for w in incoming),a,incoming)
                count+=1
                upper[x,y]=incoming|{a}
            elif incoming:upper[x,y]=incoming|{None}
    return count

def run():
    data=[triangular(n,p) for n in range(6,21) for p in (2,3,5,7,11)]
    return dict(systems=len(data),equations=sum(x for x,y in data),full_column_ranks=sum(y for x,y in data),
        special_basis_vectors=transforms(),horizontal_active_points=sum(positions(k,m) for k in range(2,6) for m in range(2,8)))
if __name__=='__main__':
    r=run();f=Path(__file__).with_suffix('.json')
    if '--write' in sys.argv:f.write_text(json.dumps(r,indent=2)+'\n',encoding='utf8')
    else:req(json.loads(f.read_text(encoding='utf8'))==r)
    print(r)
