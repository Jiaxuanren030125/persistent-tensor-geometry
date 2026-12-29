"""Check signed scalar feasibility independently, in integer units of 1/D.

The algorithm reads only intervals and marks. It assembles all scalar Hom,
line and nonzero return conditions over F3 and solves a signed graph.
The phase-gap threshold is used for the final comparison only. This checks
the algebraic model and roundings, not any claim about a localization.
"""
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
import json


def marked(X,Y,src,tags,s):
    """Yield a*x = b*y (possibly x or y = 0) for each marked pair.

    The special tag is assigned negative sign precisely on side X.
    The joint mark is generated at the later birth by construction.
    """
    A,B = (X,Y) if src == 0 else (Y,X)
    for i,j,special in tags:
        t=max(A[i][0],A[j][0])
        assert t < min(A[i][1],A[j][1])
        t+=s
        hit_i=B[i][0]<=t<B[i][1]
        hit_j=B[j][0]<=t<B[j][1]
        # If the target mark has not started, a surviving output must vanish.
        if t < max(B[i][0],B[j][0]):
            if hit_i:yield (src,i),None,0
            if hit_j:yield (src,j),None,0
        elif hit_i and hit_j:
            yield (src,i),(src,j),(-1 if special else 1)
        # A mark supported on at most one remaining coordinate is automatic.


def solve(X,Y,tags,s,H,check):
    zero=set()
    req=set()
    graph=defaultdict(list)
    def equal(x,y,k):
        if y is None:
            zero.add(x)
        else:
            graph[x].append((y,k))
            graph[y].append((x,k))

    for src,(A,B) in enumerate(((X,Y),(Y,X))):
        for i in A:
            a,b=A[i]
            c,d=B[i]
            if not c-s<=a<d-s<=b:
                zero.add((src,i))
            # In F3 inverse equals self for both nonzero choices.
            if a+2*s<b:
                equal((src,i),(1-src,i),1)
                req.add((src,i))
        for x,y,k in marked(X,Y,src,tags,s):
            equal(x,y,k)
            H['tested_pair_equations']+=1
    # Signed graph propagation with nonzero required vertices.
    vals={}
    for root in sorted(req):
        if root in vals:continue
        q=[root];vals[root]=1
        while q:
            u=q.pop()
            if u in zero:return False
            for v,sign in graph[u]:
                if v in vals:
                    if vals[v] != sign*vals[u]:return False
                else:
                    vals[v]=sign*vals[u];q.append(v)
    if check:
        for src,(A,B) in enumerate(((X,Y),(Y,X))):
            for j in A:
                u=vals.get((src,j),0)
                if u:
                    assert B[j][0]-s<=A[j][0]<B[j][1]-s<=A[j][1]
            for x,y,k in marked(X,Y,src,tags,s):
                assert vals.get(x,0)==k*vals.get(y,0)
    return True


def check(D,pos,H):
    """pos is rotated to have 0 just after a largest circular gap."""
    t=2*D
    rho=t-pos[-1]
    assert pos[0]==0 and len(pos)>1 and all(0<j-i<=rho for i,j in zip(pos,pos[1:]))
    z=[x+j*t for j in (2,3,4) for x in pos]+[10*D]
    assert z[-1]-z[-2]==rho and all(b-a<2*D for a,b in zip(z,z[1:]))
    L,R=0,1
    p=list(range(2,2+len(z)))
    n=list(range(2+len(z),2+2*len(z)))
    X={L:(0,8*D),R:(10*D,18*D)}
    Y={L:(D,9*D),R:(11*D,19*D)}
    for a,ip,im in zip(z,p,n):
        X[ip]=(a,a+t);X[im]=(a+t,a+2*t)
        Y[ip]=Y[im]=(a+D,a+D+t)
    tags=[]
    for path in [[L]+p+[R],[L]+n+[R]]:
        tags.extend((i,j,i==n[-1] and j==R) for i,j in zip(path,path[1:]))
    # Birth and death residue sets, including initial and terminal changes.
    for side,side_offset in ((X,0),(Y,D)):
        breaks=sorted(set([b for v in side.values() for b in v]+
                          [u*D+side_offset for u in (-10,0,20)]))
        assert sorted({(v-side_offset)%t for v in breaks})==list(pos)
        # Test the first and last integer at every constant step. All relevant
        # breakpoints and samples have integer positions on this mesh.
        for b in breaks:
            for h in (b,b+1,b+t-1,b+t):
                loss=t-rho
                phase=pos[-1]+side_offset
                rounded=phase+((h+loss-phase)//t)*t
                assert not any(rounded<k<=h for k in breaks)
                H['rounding_probes']+=1

    # All changes of Hom conditions and pair marks occur at input grade
    # differences. Return constraints in [D,3D] are constant for this family:
    # the short bars never survive, the two long ones always do.
    results=[solve(X,Y,tags,s,H,True) for s in range(D,3*D+1)]
    first=next(i+D for i,x in enumerate(results) if x)
    assert all(results[first-D:]) and first==3*D-rho,(pos,D,first)
    H['shift_decisions']+=len(results)
    H['nonuniform_meshes']+=int(len(pos)*rho!=t)
    H['gap_above_one']+=int(rho>D)
    H['odd_number_of_phases']+=len(pos)%2
    H['examples']+=1
    return first


def run():
    H=Counter()
    for D in range(1,7):
        m=2*D
        for bits in product([0,1],repeat=m-1):
            pos=(0,)+tuple(j+1 for j,t in enumerate(bits) if t)
            if len(pos)==1:continue
            if max(b-a for a,b in zip(pos,pos[1:]))<=m-pos[-1]:check(D,pos,H)
    uniform={n:check(n,tuple(range(0,2*n,2)),H) for n in range(2,27)}
    # One peculiar two-phase case, phases 0 and 1/101, gap 201/101.
    assert check(101,(0,1),H)==102
    return dict(cases=H,uniform_first_shift_in_units_of_inverse_n=uniform)


if __name__=='__main__':
    report=json.dumps(run(),sort_keys=True,indent=2)
    a=Path(__file__).with_suffix('.json')
    if a.exists():assert a.read_text(encoding='utf8').strip()==report
    else:a.write_text(report+'\n',encoding='utf8')
    print(report)
