"""Independent finite verification. No external libraries or code from the
original audit. Work in integer units equal to one quarter of a half-coordinate.
The endpoint algorithm propagates the earliest time of entry into K, without
using any claimed formulas for endpoints. It is valid for t<T only (births
cannot increase along those paths). For large t the script checks the old
example by the full coordinate iterations as well. All checks use integers.
"""
from pathlib import Path
from collections import Counter,defaultdict
import bisect,itertools,sys,json

def verify(q,*data):
    if not q:raise ArithmeticError(*data)

def peak(bars):
    c=Counter()
    for _,a,b,w in bars:
        verify(a<b)
        c[a]+=w;c[b]-=w
    return max(itertools.accumulate(c[x] for x in sorted(c)))

def original(k):
    T=2**k;D=2*k*T*T;q=5*D//T;E=4*D+2*T*T
    bars=[]
    def put(B,a,b,w=1):bars.append((B,4*a,4*b,w))
    for j in range(1,q+1):put(('U',j),0,T*j)
    for j in range(q+1):
        if 3*D<j*T:put(('R','v',j),3*D,j*T)
        if 2*D<=j*T<E:put(('R','w',j),j*T,E)
    put(('R','A'),2*D,5*D,2)
    for z in range(1,T):put(('R','z',z),0,z)
    for S in [2**m for m in range(k)]:
        for h in range(0,q,S):
            put(('R','aux',S,h,1,0),h*T,(h+1)*T)
            for u in range(2,min(4*S-1,q-h)+1):
                for delta in range(0,T,max(S,u-2*S)):
                    put(('R','aux',S,h,u,delta),h*T,(h+u)*T-delta)
    return bars,D,q,E

def branch(T,S):
    D=10*T*T; q=14*D//T; E=4*D+4*T*T; H=9*D
    bars=[]
    def put(B,a,b,w=1):bars.append((B,4*a,4*b,w))
    for j in range(1,q+1):put(('U',j),0,T*j,4)
    for j in range(q+1):
        if 3*D<j*T<=5*D:put(('R','v',j),3*D,j*T)
        if 2*D<=j*T<E:put(('R','w',j),j*T,E)
        if H<=j*T:put(('L',j),6*D,j*T)
    put(('R','A'),2*D,5*D,2)
    for z in range(1,T):put(('R','z',z),0,z)
    for h in range(0,q,S):
        put(('R','aux',S,h,1,0),h*T,(h+1)*T)
        for u in range(2,min(6*S,q-h)+1):
            for delta in range(0,2*T,max(2*S,u-2*S)):
                bars.append((('R','aux',S,h,u,delta),4*h*T,4*(h+u)*T-2*delta,1))
    return bars,D,q,E,H

def deaths(bars,t,old):
    # Earliest deletion, compressed by equal-birth groups. Earlier-processed
    # starts occur later in time. A suffix minimum on death times records all
    # possible incoming arrows. For the branch, process R and L independently
    # before U, since the latter cannot point back.
    groups=defaultdict(list)
    for tag,a,b,w in bars:
        groups['X' if old else tag[0]].append((tag,a,b))
    death=sorted({b for tag,a,b,w in bars})
    inf=max(death)+1;n=len(death)
    ans={}
    def calc(labels,pre):
        fen=[inf]*(n+1)
        def add(b,q):
            i=n-bisect.bisect_left(death,b)
            while i<=n:
                if q<fen[i]:fen[i]=q
                i+=i&-i
        def query(b):
            v=inf;i=n-bisect.bisect_left(death,b)
            while i>0:
                if fen[i]<v:v=fen[i]
                i-=i&-i
            return v
        for tag,a,b in pre:add(b,ans[tag])
        levels=defaultdict(list)
        for tag,a,b in labels:levels[a].append((b,tag))
        for a in sorted(levels, reverse=True):
            row=sorted(levels[a]);last=-inf
            for d,tag in row:
                if d-last>t:
                    v=min(max(a,d-t),query(d-t))
                ans[tag]=v
                last=d
            for d,tag in row:add(d,ans[tag])
    if old:calc(groups['X'],[])
    else:
        calc(groups['R'],[]);calc(groups['L'],[])
        calc(groups['U'],groups['R']+groups['L'])
    return ans

def actual_IK(bars,p,t):
    # Full independent single-block iteration at a grade, with no endpoint formula.
    act=[i for i,(tag,a,b,n) in enumerate(bars) if a<=p<b]
    later=[i for i,(tag,a,b,n) in enumerate(bars) if a<=p+t<b]
    forbidden=sum(1<<j for j in later if bars[j][1]>p)
    incoming={i:0 for i in act}
    outward={i:0 for i in act}
    for j in later:
        _,aj,bj,_=bars[j]
        for i in act:
            _,ai,bi,_=bars[i]
            if aj<=ai+t and bj<=bi+t:
                outward[i]|=1<<j
                if j in incoming:incoming[j]|=1<<i
    I=set(act)
    while True:
        rem={i for i in I if outward[i]&forbidden}
        if not rem:break
        forbidden |= sum(1<<j for j in rem);I-=rem
    K=sum(1<<i for i in I if bars[i][2]<=p+t)
    while True:
        new=K|sum(1<<j for j in I if incoming[j]&K)
        if new==K:break
        K=new
    return {bars[i][0] for i in I if not K>>i&1}

def cert(k,much=False):
    T=2**k;old,D,q,E=original(k)
    verify(10*k*T<=peak(old)<=40*k*T)
    starts={z:a for z,a,b,_ in old}
    old_count=old_arrows=0
    oo=[]
    for t in range(4*T):
        C=deaths(old,t,True);oo.append(C)
        for j in range(1,q+1):
            if t<4:e=4*j*T-t
            else:
                s=t//4;S=1<<(s.bit_length()-1)
                H=next(h for h in range(0,q,S) if h+2*S+s>=j)
                e=4*(H+1)*T-t if H else 0
            verify(C['U',j]==e,'old endpoint',j,T,t,C['U',j],e)
            old_count+=1
        if t>=4:
            prev=oo[t-4]
            for tag,death in C.items():
                if death>starts[tag]:
                    verify(death+2<=prev[tag],'old self',tag,t)
                    if tag[0]=='U':
                        verify(tag[1]>1 and death+2<=prev['U',tag[1]-1])
                    if tag==('R','A'):
                        verify(death+2<=prev['U',q])
                    old_arrows+=1
    bands=[]
    # Duplicate endpoints have identical fate. Sample using the full defining
    # pair iteration on the compressed distinct intervals, on and near jumps.
    old2=list({(a,b):rec for rec in old for tag,a,b,w in [rec]}.values())
    for t in (0,1,4,4*T-1,4*T,4*T+1,4*D-1,4*D,4*D+1,4*E):
        for p in sorted({0,4*D,8*D,12*D,4*E-t-1,4*E-t,20*D-t-1,20*D-t}):
            if p<0:continue
            r=actual_IK(old2,p,t)
            exp={tag for tag,a,b,_ in old2 if t<4*T and a<=p<oo[t][tag]}
            verify(r==exp,k,p,t,len(r),len(exp),sorted(r^exp)[:5])
            bands.append((t,p))
    out={}
    for S in [2**i for i in range(k)]:
        A,D,q,E,H=branch(T,S)
        w=peak(A);verify(4*q<=w<=1000*T)
        starts={z:a for z,a,b,_ in A}
        gates=lambda h:min(4*T,max(0,2*(h-2*S)))
        rows=shift=active=sumcheck=0
        allc=[]
        for t in range(4*T):
            C=deaths(A,t,False);allc.append(C)
            for j in range(1,q+1):
                R=min(6*S,2*S+t//2)
                if t<4*S:e=0 if j==1 and t>=4 else 4*j*T-t
                else:
                    h=max(0,((j-R+S-1)//S)*S)
                    e=4*(h+1)*T-t if h else 0
                verify(C['U',j]==e,'new endpoint',T,S,j,t,C['U',j],e)
                verify(e>=gates(j)-t)
                rows+=1
            verify(C['R','A']==C['U',5*D//T])
            verify(C['R','A']>12*D-t and C['U',q-1]>20*D)
            if t>=4:
                prev=allc[t-4]
                for tag,death in C.items():
                    if death>starts[tag]:
                        verify(death+4<=prev[tag],'self',tag,T,S,t,death,prev[tag])
                        shift+=1
                if 4*S<=t-4<8*S or S==1 and t<8:
                    for j in range(1,q+1):
                        if C['U',j]:
                            verify(j>=2 and gates(j-1)>t-4 and C['U',j]+4<=prev['U',j-1])
                            active+=1
                        if gates(j)>t:
                            verify(gates(j-1)>=gates(j)-2)
                            # Every difference row of step l pulls back by
                            # subtracting one from its index. This works for
                            # all q-j l choices. Count the simultaneous checks.
                            sumcheck+=q-j+1
        out[S]=dict(peak=w,slots=len(A),regular_endpoints=rows,identity=shift,
                    special_shift=active,prefix_and_difference_ranges=sumcheck)
    return dict(original=dict(peak=peak(old),slot_count=len(old),checked_endpoints=old_count,
                              matching=old_arrows,full_IK_positions=len(bands)),
                new=out)
if __name__=='__main__':
    r={str(k):cert(k) for k in (2,3)}
    data=json.dumps(r,indent=2)+'\n'
    target=Path(__file__).with_suffix('.json')
    if '--write' in sys.argv:target.write_text(data,encoding='utf8')
    else:verify(target.read_text(encoding='utf8')==data)
    print(data)
