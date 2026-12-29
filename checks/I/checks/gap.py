"""Check the actual sparse six-arm specification (shorter bounds from the paper)."""
import json,sys,itertools,random
from pathlib import Path
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'lab'));sys.dont_write_bytecode=True
from gap import Flags,cycle,complete,require

def rank2(xs):
    mat={}
    for x in xs:
        while x:
            j=x.bit_length()-1
            if j in mat:x^=mat[j]
            else:mat[j]=x;break
    return len(mat)

def elimination(F,i,e):
    ids={};cols=[]
    for x in F.mask(i,e):
        col=0
        for row,sgn in F.rows(x):
            col^=1<<ids.setdefault(row,len(ids))
        cols.append(col)
    require(len(cols)-rank2(cols)==F.wdim(i,e),i,e)
    return len(cols)

def translated(F,x,w):
    j,a,b=x
    if j<F.V:return (j,a+w[j],0)
    u,v=F.edges[j-F.V];return (j,a+w[u],b+w[v])
def test_shift(F,j,w):
    n=0
    for i,e in itertools.product(range(F.c-j+1),(0,1)):
        new=set(F.mask(i+j,1-e))
        for x in F.mask(i,e):
            for y in (w,[-t for t in w]):
                z=translated(F,x,y);require(z in new,z)
                def move(row):
                    if row[0]==1:return row
                    h,b,q,a=row;return h,b,q,(a+y[F.edges[b][q]])%F.p
                require([(move(row),e) for row,e in F.rows(x)]==list(F.rows(z)))
                n+=1
    return n

def test_markers():
    F=Flags(1,**cycle(3));w=[-1,0,1]
    perm=[F.index(*translated(F,x,w)) for x in F.base()]
    require(sorted(perm)==list(range(F.dimL)))
    def translate(i):
        a,b=divmod(i,F.dimL);return a*F.dimL+perm[b]
    total=0
    for t in range(1,6):
        cols=list(F.marker(t));require(len(cols)==F.dimU)
        for i,col in enumerate(cols):
            require(max(col)<2*F.dimU and len(set(col))==len(col))
            require(tuple(map(translate,col))==cols[translate(i)])
            total+=1
    return total

def brute():
    total=0;levels={}
    pairs=list(itertools.combinations(range(4),2))
    for c in (1,3,5):
        for mask in range(1,2**len(pairs)):
            edges=[uv for i,uv in enumerate(pairs) if mask>>i&1]
            f=Flags(c,4,edges)
            def ok(j):
                reached={0};moves=set()
                for t in range(j):
                    reached={(x+d)%f.m for x in reached for d in (-1,1)}
                    if t%2==0:moves.update(reached)
                return any(all((x[b]-x[a])%f.m in moves for a,b in edges)
                           for x in ((0,)+tail for tail in itertools.product(range(f.m),repeat=3)))
            for j in range(1,c+1,2):
                require(ok(j)==(f.possible(j) is not None))
                total+=1
            d=f.spec()['distance_by_theorem']
            levels[c,d]=levels.get((c,d),0)+1
            require((d<=c)==(len(edges)<6))
    return total,{str(k):v for k,v in sorted(levels.items())}

def test():
    graphs={'cycle':cycle(9),'triangle':cycle(3),'complete4':complete(4)}
    expected=json.loads((root/'samples'/'gap.json').read_text(encoding='utf8'))
    cols=steps=0
    for name,g in graphs.items():
        f=Flags(3,**g);r=f.spec()
        require(json.loads(json.dumps(r))==expected[name])
        for i in range(4):
            for e in range(2):cols+=elimination(f,i,e)
        if r['short_labels'] is not None:
            steps+=test_shift(f,r['distance_by_theorem'],r['short_labels'])
    return dict(columns=cols,translations=steps,marker_columns=test_markers(),
                brute_force=json.loads(json.dumps(brute())))
if __name__=='__main__':
    r=test();p=Path(__file__).with_suffix('.json')
    if '--write' in sys.argv:p.write_text(json.dumps(r,indent=2)+'\n',encoding='utf8')
    else:require(r==json.loads(p.read_text(encoding='utf8')))
    print(r)
