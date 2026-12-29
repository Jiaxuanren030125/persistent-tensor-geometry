import runpy,itertools
S=runpy.run_path("audits/pruning/verify.py",run_name="pc")
def compressed(X,n=2,h=2,g=3):
 d=n*(h+2)
 L=tuple(1<<j for j in range(d));R=tuple(x<<d for x in L)
 marks=[L,R,tuple(x+y for x,y in zip(L,R)),tuple(x+((x>>n)<<d)for x in L)]
 def at(i):
     return tuple(x<<(n*(j+1)) for j,F in enumerate(X)for x in (F[i]if i<len(F)else (1,2)))+R[-n:]
 return 2*d,[[M]*g for M in marks]+[[at(i)for i in range(g)]]
arms=( [(1,)]*3,[(2,)]*2,[(3,)], [(),(1,),(1,2)], [(2,),(1,2)],[(3,),(1,2),(1,2)] )
arms=tuple(A+[(1,2)]*(3-len(A)) for A in arms)
graphs=list(itertools.product(arms,repeat=2))
nchecks=corechecks=0
for x in graphs:
 n,a=compressed(x)
 for tau in range(3):
     d,c=S['core_all'](x,2,tau)
     dd,cc=S['core_all'](a,n,tau)
     assert d==dd,(d,dd)
     new=[[c[u]for u in one]for one in x]
     nn,comp=compressed(new)
     for Xa,Xb in zip(a,comp):
         for cell,expected in zip(Xa,Xb):
             assert S['eq_subspace'](cc[cell],expected),(x,cell,expected)
             corechecks+=1
 for y in graphs:
     _,b=compressed(y)
     for tau in range(3):
         hom=S['shifted_hom'](x,y,tau,2);new=S['shifted_hom'](a,b,tau,n)
         assert len(hom)==len(new),(x,y,len(hom),len(new),tau)
         nchecks+=1
print(dict(flags=len(graphs),corechecks=corechecks,delayed_hom=nchecks))