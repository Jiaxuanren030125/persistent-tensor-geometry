"""Exact checks for notes/ALT-analytic.md. Python 3.10+, standard library only.

python checks/alt_analytic.py --verify
python checks/alt_analytic.py --write    # deliberately replace the certificate

The proofs for arbitrary fields, interleavings, realizations and all arities are
on paper. This program checks finite witnesses and a restricted minimality search.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from json import dumps
from math import gcd, prod
from pathlib import Path


CERT = Path(__file__).with_suffix(".json")
TERMS = (((1, 2, 4), 2), ((1, 2, 8), -2), ((1, 4, 8), 1))
PAD = (1, 2, 3)
LEGS = ("U", "V", "W")
SIGNS = (+1, -1)


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


def parity(triple):
    return (-1) ** sum(i > j for i, j in combinations(triple, 2))


def blocks(sign, padded=True):
    out = []
    for triple, m in TERMS:
        for order in permutations(triple):
            count = sign * m * parity(order)
            out.extend([order] * max(0, count))
    return out + ([PAD] if padded else [])


def dims(block_list):
    return tuple(map(sum, zip(*((a*c, a*b, b*c) for a,b,c in block_list))))


def check_flattenings(block_list):
    # U=(i,k), V=(i,j), W=(j,k). Rows of every flattening have
    # nonempty, pairwise-disjoint supports. This avoids modular tests.
    support = [( (r,i,k), (r,i,j), (r,j,k) )
               for r,(a,b,c) in enumerate(block_list)
               for i,j,k in product(range(a),range(b),range(c))]
    for leg, d in enumerate(dims(block_list)):
        require(len({z[leg] for z in support}) == d, "empty row")
        require(len({z[:leg]+z[leg+1:] for z in support}) == len(support),
                "a flattening column contains two rows")
    return len(support)


def rank_signature(block_list, leg):
    # A slice along U has a*c parameters, each matrix repeated b times.
    def one(a,b,c):
        m,r,s = ((b,a,c),(c,a,b),(a,b,c))[leg]
        return (m, min(r,s), max(r,s))
    return sorted(one(*t) for t in block_list)


def rank_histogram(signature, q):
    hist = Counter({0:1})
    for m,u,v in signature:
        one = {}
        for r in range(u+1):
            top = prod((q**u-q**j)*(q**v-q**j) for j in range(r))
            den = prod(q**r-q**j for j in range(r))
            require(top % den == 0, "Gaussian count not integral")
            one[m*r] = top//den
        require(sum(one.values()) == q**(u*v), "matrix population")
        acc = Counter()
        for x,y in product(hist,one):
            acc[x+y] += hist[x]*one[y]
        hist = acc
    return hist


def bias(hist, q, coefficient_rank):
    return sum(Fraction(n, q**(r*coefficient_rank)) for r,n in hist.items()) / sum(hist.values())


def test_histograms():
    results = {}
    for padded in (False,True):
        a,b = [blocks(sign,padded) for sign in SIGNS]
        require(dims(a)==dims(b)==((127,126,130) if padded else (124,124,124)), "sizes")
        require(check_flattenings(a)==check_flattenings(b)==(246 if padded else 240), "support")
        entry = dict(dimensions=dims(a), component_count=len(a),
                     matrix_terms=check_flattenings(a), plus=a, minus=b, legs={})
        q2_singletons=[]
        for leg,name in enumerate(LEGS):
            sa,sb = rank_signature(a,leg),rank_signature(b,leg)
            require(sa==sb, "failure of symbolic factor matching")
            for q in (2,3,4,5,9):
                ha,hb = rank_histogram(sa,q),rank_histogram(sb,q)
                require(ha==hb and sum(ha.values())==q**dims(a)[leg], "rank histograms")
                for s in (0,1,2,3):
                    require(bias(ha,q,s)==bias(hb,q,s), "bias mismatch")
            h2=rank_histogram(sa,2)
            q2_singletons.append(bias(h2,2,1))
            entry["legs"][name] = dict(signature=sa, max_rank=max(h2),
                                        q2_bias=[str(bias(h2,2,x)) for x in (1,2,3)])
        require(len(set(q2_singletons))==1, "analytic rank must not depend on contraction leg")
        results["padded" if padded else "unpadded"] = entry
    return results


def poly_mul(f,g):
    out = Counter()
    for a,i in f.items():
        for b,j in g.items():
            out[tuple(x+y for x,y in zip(a,b))] += i*j
    return out


def reduce_xyz(f):
    """Impose xyz=4 by removing all full triples from each monomial."""
    out=Counter()
    for powers,m in f.items():
        s=min(powers)
        out[tuple(i-s for i in powers)] += m*4**s
    return sorted((k,v) for k,v in out.items() if v)


def integer_root_bound(n, e, places=25):
    scale=10**places
    k=n*scale**e
    lo,hi=0,(n+1)*scale
    while lo+1<hi:
        mid=(lo+hi)//2
        if mid**e<=k:
            lo=mid
        else:
            hi=mid
    require(lo**e<=k<hi**e,"root certification")
    return lo,hi


def test_triangle():
    # Check the Laurent polynomial identity exactly before evaluating any root.
    f=Counter()
    for sign in SIGNS:
        for t in blocks(sign,False):
            exps=tuple(z.bit_length()-1 for z in t)
            require(all(z==2**k for z,k in zip(t,exps)), "nondyadic edge")
            f[exps]+=2*sign
    zero=(0,0,0)
    x,y,z=(1,0,0),(0,1,0),(0,0,1)
    rhs={zero:-1}
    for u,v in ((x,y),(x,z),(y,z)):
        rhs=poly_mul(rhs,{v:1,u:-1})
    for u in (x,y,z):
        rhs=poly_mul(rhs,{u:1,zero:-2})
    require(reduce_xyz(f)==reduce_xyz(rhs), "Vandermonde factorization")
    gap=[]
    for padded in (False,True):
        # Semiperimeter 6, sides 3,4,5. Bound F+, F- in units of 10^-25.
        bounds=[]
        for sign in SIGNS:
            intervals=[integer_root_bound(a**3*b**4*c**5,6)
                       for a,b,c in blocks(sign,padded)]
            bounds.append(tuple(map(sum,zip(*intervals))))
        lower=bounds[0][0]-bounds[1][1]
        upper=bounds[0][1]-bounds[1][0]
        require(0<lower<=upper, "nonpositive gap")
        gap.append(dict(padded=padded, positive=bounds[0], negative=bounds[1],
                        difference=[lower,upper]))
    return {"unit":"10^-25", "normalized_sides":["1/2","2/3","5/6"],
            "exact_identity_verified":True,"bounds":gap}


def collinear_row(a,b,c):
    # Coefficients at ratios >1 for exponent vector (1,t,1-t).
    # E.g. order (b,c,a) contributes ab*(c/a)^t.
    row=Counter()
    for u,v,w in permutations((a,b,c)):
        if v>w:
            row[Fraction(v,w)]+=u*w*parity((u,v,w))
    return tuple(sorted((r,k) for r,k in row.items() if k))


def minimal_search(limit=124):
    """Cost-bounded exact enumeration in the alternating triangle family only."""
    entries=sorted((a*b+b*c+a*c,(a,b,c),collinear_row(a,b,c))
                   for c in range(3,limit//3+1) for b in range(2,c)
                   for a in range(1,b) if gcd(a,b,c)==1 and a*b+b*c+a*c<=limit)
    ratios=sorted({r for _,_,row in entries for r,_ in row})
    # Each coordinate of every assembled row is at most the budget
    # in absolute value. Balanced base 512 gives an injective encoding.
    require(2*limit<512,"balanced radix")
    weights={r:512**j for j,r in enumerate(ratios)}
    enc=[]
    for cost,_,row in entries:
        require(sum(abs(k) for _,k in row)<=cost,"coefficient bound")
        enc.append(sum(weights[r]*k for r,k in row))
    tested=0
    path=[]
    solutions=[]
    def walk(start,budget,signature):
        nonlocal tested
        if path:
            tested+=1
            if not signature:
                solutions.append((limit-budget,tuple(path)))
        for i in range(start,len(entries)):
            cost,t,_=entries[i]
            if cost>budget:
                break
            for m in range(1,budget//cost+1):
                for k in ((m,-m) if path else (m,)):
                    path.append((t,k))
                    walk(i+1,budget-m*cost,signature+k*enc[i])
                    path.pop()
    walk(0,limit,0)
    require(solutions==[(124,TERMS)], "additional solution or missing candidate")
    return dict(scope="alternating integer triangle sums, primitive triples only, global sign fixed",
                maximum_cost=limit,primitive_triples=len(entries),ratio_count=len(ratios),
                nonempty_signed_combinations=tested,solutions=solutions)


def test_masks():
    ids=("+1","-1","+2","-2")
    selected_a={"+1","-1"}
    selected_b=({"+1","-2"},{"+2","-1"})
    masks=[{(z in selected_a,z in b):z for z in ids} for b in selected_b]
    require(all(len(m)==4 for m in masks),"mask multiplicity")
    stats=[]
    def active(i,j,ma,mb):
        return (i=="O" or i=="A" and ma) and (j=="O" or j=="B" and mb)
    for i,j in product("OABC",repeat=2):
        values=[]
        for m in masks:
            selected=[m[r] for r in m if active(i,j,*r)]
            bs=[block for z in selected for block in blocks(+1 if z[0]=="+" else -1)]
            values.append([rank_signature(bs,leg) for leg in range(3)])
        require(values[0]==values[1],f"mask mismatch {i}{j}")
        n=len(values[0][0])//len(blocks(+1))
        if n:
            stats.append([i,j,n])
    require(stats==[["O","O",4],["O","B",2],["A","O",2],["A","B",1]],"active table")
    return dict(active_at_O=stats,number_of_queries=16)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    options=parser.add_mutually_exclusive_group()
    options.add_argument("--write",action="store_true")
    options.add_argument("--verify",action="store_true")
    args=parser.parse_args()
    result=dict(domain="finite certificates only",checked_q=[2,3,4,5,9],
                histograms=test_histograms(),triangle=test_triangle(),
                masks=test_masks(),restricted_search=minimal_search())
    data=dumps(result,ensure_ascii=True,indent=2,sort_keys=True)+"\n"
    if args.write:
        CERT.write_text(data,encoding="utf-8",newline="\n")
    if args.verify:
        require(CERT.read_text(encoding="utf-8")==data,"certificate mismatch")
    if args.verify or args.write:
        print("PASS", CERT.name, result["restricted_search"]["nonempty_signed_combinations"],
              "signed alternating sums checked")
    else:
        print(data,end="")


if __name__=="__main__":
    main()
