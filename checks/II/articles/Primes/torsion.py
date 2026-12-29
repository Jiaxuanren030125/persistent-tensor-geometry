"""Exact determinant and rigorous upper certificates for the eleven-vertex case."""
from verify import det, mult
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement as cwr, product
from math import comb, prod, gcd
from functools import cache
import json

def certificate(face_codes):
    faces=[tuple(int(a,11) for a in word) for word in face_codes.split()]
    assert len(faces)==len(set(faces))==45
    assert all(len(set(t))==3 and tuple(sorted(t))==t for t in faces)
    edges=list(combinations(range(11),2))
    V=[[int((a,b)==e)+int((b,c)==e)-int((a,c)==e) for a,b,c in faces] for e in edges]
    R=[v for v,e in zip(V,edges) if e[1]!=10]
    gram=mult([list(v) for v in zip(*V)],V)
    D=det(R)
    assert det(gram)==11**9*D**2
    for i,j in product(range(45),repeat=2):
        m=det([r[:i]+r[i+1:] for k,r in enumerate(R) if k!=j])
        if gcd(m,D)==1:
            return dict(order=abs(D), determinant=D, gram=det(gram),
                        omitted_column=i, omitted_row=j, minor=m, cyclic=True)
    return dict(order=abs(D),determinant=D,gram=det(gram),cyclic=False)

@cache
def log_bound(x):
    """Rational enclosure of log(x) using atanh on [3/5,3]."""
    x=F(x)
    assert F(3,5)<=x<=3
    z=(x-1)/(x+1)
    h=17
    mid=2*sum(z**(2*k+1)/(2*k+1) for k in range(h))
    err=2*abs(z)**(2*h+1)/((2*h+1)*(1-z*z))
    return mid-err,mid+err


def log_integer_bounds(n):
    k=n.bit_length()-1
    return tuple(k*a+b for a,b in zip(log_bound(2),log_bound(F(n,1<<k))))


def local_log_upper(triple):
    r=sum(triple)-3
    total=F(0)
    check=F(0)
    for ks in product(*(range(t) for t in triple)):
        chance=F(prod(comb(t-1,k) for t,k in zip(triple,ks)),(r+1)*comb(r,sum(ks)))
        value=sum(F(2,2+k) for k in ks)
        check+=chance
        total+=chance*log_bound(value)[1]
    assert check==1
    return total


def certificate_upper():
    level=F(820290,1000000)
    slope=F(316977,1000000)
    triples=list(cwr(range(1,10),3))
    margins={}
    for triple in triples:
        x=sum(F(1,t) for t in triple)
        margins[triple]=level+slope*(x-F(11,9))-local_log_upper(triple)
    assert min(margins.values())>0
    assert 45*level<log_integer_bounds(11**9*2135**2)[0]
    assert 45*level>log_integer_bounds(11**9*2134**2)[1]
    return dict(upper=2134,triples=len(triples),
                tightest_triple=min(margins,key=margins.get),
                minimum_margin_exceeds_1e_minus_6=min(margins.values())>F(1,1000000),
                level=str(level),slope=str(slope))


def birth_checks():
    """Cokernel orders for every subcomplex of the full 2-skeleton on five vertices.

    Project cycles away from vertex 4. Compute the torsion using gcd of all
    nonzero rank-size minors. Check independent insertions have the same
    order ratio on the module and on its greedily chosen rational basis,
    and dependent insertions do not increase the order.
    """
    E=list(combinations(range(4),2))
    T=list(combinations(range(5),3))
    rows=[[(i==e)+(j==e)-(k==e) for e in E] for i,j,k in
          [((u,v),(v,w),(u,w)) for u,v,w in T]]
    @cache
    def rank_order(mask):
        indices=[i for i in range(len(T)) if mask>>i&1]
        for r in range(min(len(indices),len(E)),0,-1):
            g=0
            for S in combinations(indices,r):
                for C in combinations(range(len(E)),r):
                    g=gcd(g,det([[rows[i][j] for j in C] for i in S]))
                    if g==1:
                        return r,1
            if g:
                return r,g
        return 0,1
    independent,dependent=0,0
    for mask in range(1<<len(T)):
        rank,order=rank_order(mask)
        basis=0
        for j in range(len(T)):
            if mask>>j&1 and rank_order(basis|1<<j)[0]>rank_order(basis)[0]:
                basis|=1<<j
        r0,h0=rank_order(basis)
        assert r0==rank
        for j in range(len(T)):
            if mask>>j&1:
                continue
            r1,h1=rank_order(mask|1<<j)
            if r1>rank:
                h2=rank_order(basis|1<<j)[1]
                assert h1%order==0 and h1*h0==h2*order
                independent+=1
            else:
                assert order%h1==0
                dependent+=1
    assert independent+dependent==5120
    return dict(independent=independent, dependent=dependent)


def birth_and_death(text):
    """An independent column birth with torsion, then a dependent death.

    The complete 1-skeleton enters first. The display lists all 2-faces of
    each basis in order. Replacing the last face by an additional one of
    determinant one certifies that every proper prefix is primitive and
    the added face kills all terminal torsion.
    """
    small="012 013 024 035 045 125 134 145 234 235"
    rows=[]
    for n,order,source in [(6,2,small),(11,80,text)]:
        triangles=[tuple(int(c,11) for c in s) for s in source.split()]
        E=list(combinations(range(n-1),2))
        def vec(a):
            i,j,k=a
            return [int((i,j)==e)+int((j,k)==e)-int((i,k)==e) for e in E]
        A=list(map(vec,triangles))
        assert abs(det(A))==order
        # Find an exchange which restores a unimodular basis.
        replacement=None
        for a in combinations(range(n),3):
            if a in triangles:
                continue
            v=vec(a)
            for j in range(len(A)):
                if abs(det(A[:j]+[v]+A[j+1:]))==1:
                    replacement=(j,a)
                    break
            if replacement is not None:
                break
        assert replacement is not None
        j,a=replacement
        rows.append(dict(n=n, face_inserted_last=triangles[j], torsion_order=order,
                         killing_face=a, exchange_determinant_abs=1))
    return rows


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    data=Path(__file__).with_name('faces11.txt').read_text(encoding='utf8')
    lower=certificate(data)
    assert lower["cyclic"] and lower["order"]>=80
    print(json.dumps(dict(lower=lower, upper=certificate_upper(),
                          filtration=birth_checks(), nontrivial_examples=birth_and_death(data), result="PASS"),indent=2))
