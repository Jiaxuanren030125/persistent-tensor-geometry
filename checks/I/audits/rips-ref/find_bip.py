from itertools import combinations_with_replacement
from functools import cache
from collections import defaultdict
def subs(x):
    if x==0:return
    y=x
    while y:
        yield y;y=(y-1)&x
def inv(rows,b):
    table=[0]*(len(rows)+b+1)
    def more(i,s,u):
        if i==len(rows):
            table[s+b-u.bit_count()]+=1
        else:
            more(i+1,s,u)
            more(i+1,s+1,u|rows[i])
    # polynomial in q, so expand (q-1)^s.
    import math
    def comp(i,s,u):
        if i==len(rows):
            j=b-u.bit_count()
            for t in range(s+1):table[j+t]+=math.comb(s,t)*(-1)**(s-t)
        else:
            comp(i+1,s,u)
            comp(i+1,s+1,u|rows[i])
    comp(0,0,0)
    return tuple(table)
def block(rows,b):
    n=len(rows)
    C=[i**(2/3) for i in range(n*b+1)]
    @cache
    def lower(x,y):
        if not x or not y:return 0
        i=(x&-x).bit_length()-1
        v=lower(x-(1<<i),y)
        for r in subs(x):
            if not r&(1<<i):continue
            all=y
            for h in range(n):
                if r>>h&1:all&=rows[h]
            if not all:continue
            for c in subs(all):
                v=max(v,C[c.bit_count()*r.bit_count()]+lower(x^r,y^c))
        return v
    @cache
    def upper(rs):
        p=next((j for j in range(n) if rs[j]),None)
        if p is None:return 0
        best=sum(C[r.bit_count()] for r in rs)
        i=rs[p]&-rs[p]
        mask=sum(1<<j for j in range(n) if rs[j]&i)
        for q in subs(mask):
            if not q&(1<<p):continue
            cols=rs[p]
            for j in range(n):
                if q>>j&1:cols&=rs[j]
            for c in subs(cols):
                if not c&i:continue
                nxt=tuple(w^c if q>>j&1 else w for j,w in enumerate(rs))
                best=min(best,C[q.bit_count()*c.bit_count()]+upper(nxt))
        return best
    low=lower((1<<n)-1,(1<<b)-1)
    up=upper(tuple(rows))
    upper.cache_clear();lower.cache_clear()
    return low,up
def main(n,b):
    best={}
    counter=0
    for rows in combinations_with_replacement(range(1,1<<b),n):
        if sum(x.bit_count() for x in rows)>14:continue
        cs=[sum((w>>j)&1 for w in rows) for j in range(b)]
        if not all(cs) or cs!=sorted(cs,reverse=True):continue
        counter+=1
        key=inv(rows,b)
        lo,up=block(rows,b)
        l,u,i,j=best.get(key,(0,1000,None,None))
        if lo>l:l=lo;i=rows
        if up<u:u=up;j=rows
        if l>u+1e-6:print(n,b,key,l,u,i,j,flush=True);return
        best[key]=(l,u,i,j)
    print(n,b,counter,"none",flush=True)
if __name__=='__main__':
    for n,b in ((3,3),(4,3),(4,4),(5,3),(6,3),(5,4),(7,3),(6,4),(5,5)):
        main(n,b)
