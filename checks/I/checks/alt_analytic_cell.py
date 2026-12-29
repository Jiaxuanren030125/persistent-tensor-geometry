"""Build and check the fixed simplicial 5-cell unit in ALT-analytic.md §12.4.

Python 3.10+, standard library. Does not instantiate any enormous cloud.
"""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import json


def require(cond, why):
    if not cond:
        raise ArithmeticError(why)


def staircase(left, right):
    # Ordered product of two simplices, one maximal simplex per monotone path.
    last=len(left)+len(right)-2
    for ascents in combinations(range(last),len(left)-1):
        i=j=0
        row=[(left[0],right[0])]
        for a in range(last):
            if a in ascents:
                i+=1
            else:
                j+=1
            row.append((left[i],right[j]))
        yield tuple(row)


def collapse(v):
    level,i=v
    return -1 if level<0 else i if level==0 else 4


def ball(base,collars):
    """Cone followed by collars; target is the suspension of the base."""
    source=[]
    target=[]
    for facet in base:
        source.append(((-1,0),)+tuple((0,i) for i in facet))
        for top in (-1,4):
            target.append(tuple(sorted((top,)+facet)))
        for j in range(collars):
            for prism in staircase(facet,(j,j+1)):
                source.append(tuple(sorted(((h,i) for i,h in prism),
                                           key=lambda v:(collapse(v),v))))
    return source,target


def product_cells(a,b):
    return [s for x in a for y in b for s in staircase(x,y)]


def orient(simplices):
    """Integral orientation propagation across the dual graph."""
    incidences=defaultdict(list)
    for i,s in enumerate(simplices):
        for j in range(len(s)):
            incidences[s[:j]+s[j+1:]].append((i,(-1)**j))
    require(all(len(v) in (1,2) for v in incidences.values()), "codimension one incidence")
    neighbors=defaultdict(list)
    for v in incidences.values():
        if len(v)==2:
            (i,a),(j,b)=v
            neighbors[i].append((j,-a*b))
            neighbors[j].append((i,-a*b))
    signs={0:1}
    stack=[0]
    while stack:
        i=stack.pop()
        for j,ratio in neighbors[i]:
            value=signs[i]*ratio
            if j in signs:
                require(signs[j]==value,"inconsistent orientation")
            else:
                signs[j]=value
                stack.append(j)
    require(len(signs)==len(simplices), "dual graph disconnected")
    return signs,[face for face,item in incidences.items() if len(item)==1]


def image_face(s):
    return tuple(dict.fromkeys((collapse(x),collapse(y)) for x,y in s))


def build():
    d2,s2=ball([(0,1),(1,2),(2,3),(0,3)],1)
    d3,s3=ball(list(combinations(range(4),3)),2)
    source=product_cells(d2,d3)
    target=product_cells(s2,s3)
    cs,boundary=orient(source)
    ct,closed=orient(target)
    require(not closed, "target has a boundary")
    require((len(source),len(boundary),len(target))==(3360,736,640), "unexpected triangulation")
    image=Counter()
    vertexset={x for s in source for x in s}
    images={tuple(comb) for t in target for k in range(1,len(t)+1)
                        for comb in combinations(t,k)}
    for i,s in enumerate(source):
        q=image_face(s)
        require(q in images,"not a simplicial map")
        if len(q)==6:
            image[q]+=cs[i]
    degrees={image[s]*ct[i] for i,s in enumerate(target)}
    require(len(degrees)==1 and abs(next(iter(degrees)))==1,"absolute degree")
    for s in boundary:
        q=image_face(s)
        require(all(u==4 for u,v in q) or all(v==4 for u,v in q), "boundary escaped axes")
    patches=[]
    for uv in [(0,1),(2,3)]:
        pair={(1,j) for j in uv}
        patch=next(s for s in boundary if {u for u,v in s}==pair and image_face(s)==((4,4),))
        patches.append(patch)
    require(set(patches[0]).isdisjoint(patches[1]), "overlapping gluing facets")
    return dict(scope="fixed 5-cell and its simplicial relative map",
                disk_top_simplices=[len(d2),len(d3)], vertices=len(vertexset),
                source_5_simplices=len(source),source_boundary_4_simplices=len(boundary),
                target_5_simplices=len(target),integer_degree_with_initial_orientation=next(iter(degrees)),
                degree_after_orientation_choice=1,gluing_facets=patches,
                upper_bound_simplices_per_abc=3360*63+736*511+8*7+8*15)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    opt=parser.add_mutually_exclusive_group()
    opt.add_argument("--write",action="store_true")
    opt.add_argument("--verify",action="store_true")
    args=parser.parse_args()
    result=build()
    data=json.dumps(result,sort_keys=True,indent=2)+"\n"
    cert=Path(__file__).with_suffix(".json")
    if args.write:
        cert.write_text(data,encoding="utf-8",newline="\n")
    if args.verify:
        require(cert.read_text(encoding="utf-8")==data,"certificate mismatch")
    if args.verify or args.write:
        print("PASS",cert.name,result["source_5_simplices"],"5-simplices,",
              result["source_boundary_4_simplices"],"boundary facets, degree 1 after orientation")
    else:
        print(data,end="")


if __name__=="__main__":
    main()
