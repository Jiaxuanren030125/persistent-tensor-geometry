"""Exact checks of section 9 cost support and station-swap root accounting."""
from itertools import product
import json
from pathlib import Path
def verify():
    tests=0
    stationtests=0
    rootpairs=0
    active=0
    maxratio=(0,1)
    for c,w in product((1,3,5,7,13,17),(4,8,17,33)):
        m=3*c;g=c+1;D=3*g+1;a=w+10
        A=(2*a+1)*D;L=(4*a+5)*D;H=4*L
        n=912;B=10*(n+H+1)
        assert n+1+(B+2*H)//2<B-L-2*g
        for j in range(1,w+1):
            arm=9+j;v=(a-arm)*D;u=A+(arm-1)*D
            assert 0<u-2*v<=L and v+D<H
            # Compare one midpoint which is present only before a suffix swap.
            def first_full(y):
                if y<0:return L
                i=max(1,a-y//D)
                ui=A+(i-1)*D;vi=(a-i)*D
                return min(L,ui+(g if y-vi>=g else D))
            def th(y,on):
                if on and y>=v:return min(first_full(y),u)
                return first_full(y)
            # W(l) may differ only for a single band. Record first entries
            # of the exceptional prefix, keeping one row of margin either side.
            def prefix(l,on):return B+2*l-th(l,on)-5
            left=v-1;right=v+D
            assert prefix(left,True)==prefix(left,False)
            assert prefix(right,True)==prefix(right,False)
            aa={};bb={};changes=set()
            for y in range(left+1,right+1):
                for on,store in [(True,aa),(False,bb)]:
                    lo=prefix(y-1,on);hi=prefix(y,on)
                    assert 0<=lo<=hi<=B+2*H
                    for t in range(lo+1,hi+1):
                        assert t not in store
                        store[t]=y
                changes.update(range(prefix(y,False)+1,prefix(y,True)+1))
                tests+=1
            assert set(aa)==set(bb)
            delta={i for i in aa if aa[i]!=bb[i]}
            assert delta==changes
            assert len(delta)<=3*D
            assert max(abs(aa[i]-bb[i]) for i in delta)<=D
            if len(delta)*maxratio[1]>maxratio[0]*D:maxratio=(len(delta),D)
            active+=len(delta)
            for j2 in range(1,w+1):
                # The actual copies of source and target, after flipping
                # the whole suffix, agree exactly off the designated test.
                for l,r in product((0,1),repeat=2):
                    sl=l^(j2-1>=j)
                    sr=r^(j2>=j)
                    assert ((l==r)!=(sl==sr))==(j==j2)
                    stationtests+=1
        for j in range(w+1):
            for sites in [(j,), (j,j+1) if j<w else (j,)]:
                cuts=[q for q in range(1,w+1) if q<=min(sites)]
                alt=[q for q in range(1,w+1) if q>max(sites)]
                S=cuts if len(cuts)>=len(alt) else alt
                assert len(S)>=(w-1)//2
                assert len({tuple(int(q<=t) for t in sites) for q in S})==1
                rootpairs+=1
    return {"prefix_rows":tests,"changed_helper_entries":active,"largest_changed_over_D":maxratio,
            "station_swap_patterns":stationtests,"root_incidence_patterns":rootpairs}
if __name__=='__main__':
    d=verify();print(d)
    Path(__file__).with_suffix(".json").write_text(json.dumps(d,indent=2)+"\n",encoding="utf8")
