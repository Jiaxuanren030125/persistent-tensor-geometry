"""Exact interval and mark tests for the staggered pair.

Python >=3.10, no dependencies. Times are measured in units of 1/m.
Pairs, signs and supports are constructed from their definitions.
No file other than the report and this module is an input to the checks.
"""
from fractions import Fraction as Q
from functools import lru_cache
from collections import Counter, defaultdict, deque
from itertools import chain
import json


def expect(c, *detail):
    if not c:
        raise AssertionError(detail)


def clip(v, labels):
    return {i: a for i, a in v.items() if i in labels and a % 3}


def image(v, signs, active):
    return {i: (a * signs[i]) % 3 for i, a in clip(v, active).items()
            if signs.get(i,0) % 3}


def proportional(v, w):
    if not v:
        return True
    return any({j:a*t % 3 for j,a in w.items()} == v for t in (1,2))


class Pair:
    def __init__(self, m):
        self.m=m
        self.k=6*m
        self.starts=tuple(4*m+j for j in range(self.k+1))
        self.paths=[('l',)+tuple(d+str(i) for i in range(self.k+1))+('r',)
                    for d in 'pn']
        self.bars=[]
        self.tests=Counter()
        for a in range(2):
            B={'l':(0,8*m), 'r':(10*m,18*m)}
            for j,z in enumerate(self.starts):
                B['p'+str(j)]=(z+a*m,z+(a+2)*m)
                B['n'+str(j)]=(z+(1-a)*m,z+(3-a)*m)
            self.bars.append(B)
        self.marks=[(x,) for x in self.bars[0]] + [
            (x,y) for path in self.paths for x,y in zip(path,path[1:])]

    @lru_cache(maxsize=30000)
    def basis(self,a,t):
        return {i for i,(b,d) in self.bars[a].items() if b<=t<d}

    @lru_cache(maxsize=60000)
    def mark(self,a,t,tag):
        if any(self.bars[a][i][0]>t for i in tag):
            return {}
        vec={i:1 for i in tag}
        if a==0 and tag==('n'+str(self.k),'r'):
            vec['r']=2
        return {i:s for i,s in vec.items() if t<self.bars[a][i][1]}

    def check_arrows(self):
        for a in (0,1):
            for t in range(19*self.m):
                nb=self.basis(a,t+1)
                for tag in self.marks:
                    v=self.mark(a,t,tag)
                    w=self.mark(a,t+1,tag)
                    expect(proportional(clip(v,nb),w),a,t,tag)
                    self.tests['mark arrows']+=1

    def signs(self,a,large):
        signs={i:1 for i in self.bars[a] if i[0]!='np'[a]}
        if a and large:
            signs['n'+str(self.k)]=2
        elif a:
            signs['r']=2
        return signs

    def compare(self,a,t,s,large,v):
        return image(v,self.signs(a,large),self.basis(1-a,t+s))

    def check_upper(self,large):
        s=3*self.m-1 if large else self.m
        neg_returns=0
        for a in (0,1):
            for t in range(19*self.m):
                for tag in self.marks:
                    v=self.mark(a,t,tag)
                    w=self.mark(1-a,t+s,tag)
                    z=self.compare(a,t,s,large,v)
                    expect(proportional(z,w),a,t,s,tag,v,w,z)
                    self.tests['test mark inclusions']+=1
                possible={1,2} if not large else {1}
                for i in self.basis(a,t):
                    v={i:1}
                    u=self.compare(a,t,s,large,v)
                    nw=self.compare(a,t+1,s,large,clip(v,self.basis(a,t+1)))
                    ne=clip(u,self.basis(1-a,t+1+s))
                    expect(nw==ne,a,t,s,i,nw,ne)
                    self.tests['naturality squares on basis']+=1
                    ret=self.compare(1-a,t+s,s,large,u)
                    direct=clip(v,self.basis(a,t+2*s))
                    possible={c for c in possible if ret=={i:c for i in direct}}
                    self.tests['two-shift basis returns']+=1
                expect(possible,a,t,s)
                neg_returns+=(possible=={2})
        if large:expect(not neg_returns)
        else:expect(neg_returns>0)
        return neg_returns

    def obstruction(self,s):
        # Necessary equations on arbitrary induced homomorphisms.
        # Examine only times whose crossing and return stay in the group stages.
        m=self.m
        times=sorted(set(chain(range(10*m+1),(s,10*m+s))))
        expect(max(times)+2*s<19*m and -8*m+2*s<0)
        # A variable is available precisely on coordinates present on both sides.
        # Otherwise the corresponding scalar is forced to be zero.
        edges=defaultdict(list)
        required=set()
        def variable(a,t,i):
            return (a,t,i) if (i in self.basis(a,t) and i in self.basis(1-a,t+s)) else None
        def eq(x,y,sign=1):
            if x is None and y is None:return
            edges[x].append((y,sign));edges[y].append((x,sign))
        for a in (0,1):
            for t in times:
                for tag in self.marks:
                    if len(tag)!=2:continue
                    i,j=tag
                    src=self.mark(a,t,tag)
                    tgt=self.mark(1-a,t+s,tag)
                    x=variable(a,t,i) if i in src else None
                    y=variable(a,t,j) if j in src else None
                    if i not in tgt:eq(x,None)
                    if j not in tgt:eq(y,None)
                    if len(tgt)==2:
                        # Discrete signed line condition src_i * x / tgt_i =
                        # src_j * y / tgt_j. All nonzero coefficients square to one.
                        sign=src.get(i,1)*tgt[i]*src.get(j,1)*tgt[j] % 3
                        eq(x,y,sign)
                self.tests['candidate times with pair constraints']+=1
            for a1,a2 in zip(times,times[1:]):
                for i in self.basis(a,a1):
                    left=variable(a,a1,i) if i in self.basis(1-a,a2+s) else None
                    right=variable(a,a2,i)
                    eq(left,right)
                    self.tests['necessary scalar naturality relations']+=1
        for t,i in ((0,'l'),(10*m,'r')):
            expect(i in self.basis(0,t+2*s))
            x=variable(0,t,i);y=variable(1,t+s,i)
            # xy=1 over F3 is equivalent to x=y nonzero.
            required.add(x);required.add(y);eq(x,y)
        values={None:0}
        conflict=None
        for root in sorted(required):
            if root in values:
                if values[root]==0:
                    conflict='forced zero';break
                continue
            values[root]=1
            queue=deque([root])
            while queue and not conflict:
                x=queue.popleft()
                for y,sign in edges[x]:
                    val=values[x]*sign % 3
                    if y in values and values[y]!=val:
                        conflict='inconsistent sign' if y is not None else 'forced zero'
                        break
                    if y not in values:
                        values[y]=val;queue.append(y)
            if conflict:break
        return conflict

    def run(self):
        self.check_arrows()
        neg=self.check_upper(False)
        self.check_upper(True)
        # Delay d in the scaled lattice. Odd-quarter test represents the open
        # interval between each adjacent pair of multiples of 1/2.
        samples=[]
        for j in range(4*self.m,4*(3*self.m-1)+1):
            s=Q(j,4)
            verdict=self.obstruction(s)
            expect(bool(verdict)==(s<3*self.m-1),self.m,s,verdict)
            samples.append((str(s),verdict or 'consistent'))
        return dict(m=self.m, short_labels=2*(self.k+1),marks=len(self.marks),
                    negative_return_stages_at_unit_delay=neg,comparison_checks=self.tests,
                    scalar_tests_in_scaled_time=samples)

def main():
    answer=[Pair(m).run() for m in (1,2,3,4,5,8)]
    print(json.dumps(answer,indent=2,sort_keys=True))

if __name__=='__main__':
    main()
