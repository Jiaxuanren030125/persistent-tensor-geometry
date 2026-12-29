"""Independent finite tests for the optional family of Section 9.

Time is scaled by m. The first and second chosen delays are m and c-m.
The desired final strong delay c ranges from 2m to 3m-1.
"""
from staggered import Pair, expect, clip, proportional, Q
from collections import Counter
import json


class Asym(Pair):
    def __init__(self,m,c):
        super().__init__(m)
        self.c=c
        expect(2*m<=c<3*m)
        h=3*m-c
        self.starts=tuple(list(range(m,9*m-h,h))+[9*m-h,9*m])
        self.k=len(self.starts)-1
        expect(max(b-a for a,b in zip(self.starts,self.starts[1:]))==h)
        self.paths=[('l',)+tuple(d+str(i) for i in range(self.k+1))+('r',)
                    for d in 'pn']
        self.bars=[]
        for a in range(2):
            B={'l':(a*m,2*c-a*m),'r':((9-a)*m,(7+a)*m+2*c)}
            for j,z in enumerate(self.starts):
                B['p'+str(j)]=(z+a*m,z+(a+2)*m)
                B['n'+str(j)]=(z+(1-a)*m,z+(3-a)*m)
            self.bars.append(B)
        self.marks=[(x,) for x in self.bars[0]] + [
            (x,y) for path in self.paths for x,y in zip(path,path[1:])]

    def check_maps(self):
        self.check_arrows()
        for mode,s in enumerate((self.m,self.c-self.m,self.c)):
            large=(mode==2)
            for a in (0,1):
                for t in range(0,19*self.m):
                    for tag in self.marks:
                        src=self.mark(a,t,tag)
                        tgt=self.mark(1-a,t+s,tag)
                        val=self.compare(a,t,s,large,src)
                        expect(proportional(val,tgt),a,t,s,tag,src,tgt,val)
                        self.tests['mark transport']+=1
                    possible=[{1,2},{1+a},{1}][mode]
                    for i in self.basis(a,t):
                        v={i:1}
                        u=self.compare(a,t,s,large,v)
                        nw=self.compare(a,t+1,s,large,clip(v,self.basis(a,t+1)))
                        ne=clip(u,self.basis(1-a,t+1+s))
                        expect(nw==ne,a,t,s,i,nw,ne)
                        ret=self.compare(1-a,t+s,s,large,u)
                        direct=clip(v,self.basis(a,t+2*s))
                        possible={c for c in possible if ret=={j:c for j in direct}}
                        self.tests['basis returns and squares']+=1
                    expect(possible,a,t,s,mode)

    def check_test_paths(self):
        m=self.m
        for j in range(4*m,4*self.c):
            s=Q(j,4)
            for a in (0,1):
                path=self.paths[a]
                times=[m,*self.starts[1:],9*m]
                expect(len(times)==len(path)-1)
                for tag,t in zip(zip(path,path[1:]),times):
                    src=self.mark(a,t,tag)
                    tgt=self.mark(1-a,t+s,tag)
                    expect(len(src)==2 and len(tgt)==2)
                    expect(set(src.values())=={1})
                    expect(tgt[tag[0]]==1)
                    expect(tgt[tag[1]]==(2 if a and tag[1]=='r' else 1))
                    self.tests['named line propagations']+=1
            for a,t,label in ((0,0,'l'),(1,8*m,'r')):
                expect(label in self.basis(a,t))
                expect(label in self.basis(1-a,t+s))
                expect(label in self.basis(a,t+2*s))
            expect(('r' in self.basis(0,9*m+2*s))==(s<self.c-m))
            self.tests['return tests']+=1
        expect(self.starts[-2]+3*m==9*m+self.c)
        expect('n'+str(self.k-1) not in self.basis(0,9*m+self.c))


def main():
    rows=[]
    for m,c in ((1,2),(2,5),(3,7),(3,8),(4,11),(5,12),(5,14)):
        y=Asym(m,c)
        y.check_maps()
        y.check_test_paths()
        rows.append(dict(m=m,c=c,stages=len(y.starts),scaled_bounds=[m,c-m,c],
                         counts=y.tests))
    print(json.dumps(rows,sort_keys=True,indent=2))
if __name__=='__main__':
    main()
