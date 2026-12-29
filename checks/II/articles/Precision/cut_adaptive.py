"""Exact adaptive auxiliary-cut budget at p=12 after sensor A, with integer intervals."""
from cut_budget import encode, centers, OUT

def singleton_probe(g):
    return any(len({x>>shift&255 for x in g})==len(g) for shift in range(0,56,8))

def succeeds(g,q):
    if len(g)<=1:return True
    if q==0:return False
    if q==1:return singleton_probe(g)
    for shift in range(0,56,8):
        blocks={}
        for x in g:
            k=(x>>shift)&255
            blocks.setdefault(k,[]).append(x)
        if all(succeeds(c,q-1) for c in sorted(blocks.values(),key=len,reverse=True) if len(c)>1):
            return True
    return False

def main():
    rows=encode(centers(-1,6))
    r=0
    before=-1
    D=0
    count=0
    w=0
    pair_masks=[(255<<(8*i))+(255<<(8*j)) for i in range(7) for j in range(i)]
    misses=0
    for l,(x,_) in enumerate(rows):
        while r<len(rows) and rows[r][0]-x<=(OUT>>11)+4:r+=1
        if r==before:continue
        before=r
        count+=1;w=max(w,r-l)
        win=[u for _,u in rows[l:r]]
        assert len(set(win))==len(win)
        if not any(len({u&mask for u in win})==len(win) for mask in pair_masks):
            misses+=1
            assert rows[r-1][0]-x<=(OUT>>11)-4
        if not succeeds(win,D):
            assert rows[r-1][0]-x<=(OUT>>11)-4
            while not succeeds(win,D):
                D+=1
                assert D<=7
            print("lower bound",D,"query count, sorted range",l,r,flush=True)
    print("maximal windows",count,"largest",w,"worst adaptive depth",D,"pair misses",misses,flush=True)
    assert (count,w,D,misses)==(137217,23,2,0)

if __name__=="__main__":
    if not __debug__:raise SystemExit('enable assertions')
    main()
