"""Bind the individual black-and-white papers and restore their internal links.

Build into a new directory. A semantic check compares page text, destinations
and bookmarks with the released volume. PDF object identifiers may differ.
"""
import os,sys,argparse,json,hashlib
from pathlib import Path
import pymupdf as pdf
root=Path(__file__).resolve().parents[1]
if (root/'edition').is_dir():root=root/'edition'
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def insert(source,target,offset):
    # Resolve named targets here, before a name from another chapter can collide.
    todo=[]
    for p in source:
        for l in p.get_links():
            if l['kind']==pdf.LINK_URI:
                uri=l['uri']
                spec=dict(kind=pdf.LINK_URI,uri=uri)
            elif l['kind'] in (pdf.LINK_GOTO,pdf.LINK_NAMED):
                dst=l['page'];assert 0<=dst<len(source)
                to=l.get('to',pdf.Point(0,0))
                if l['kind']==pdf.LINK_NAMED: # raw PDF coordinates for resolved name
                    v=source.resolve_names()[l['nameddest']]
                    assert v['page']==dst
                    to=pdf.Point(v['to'])*source[dst].transformation_matrix
                spec=dict(kind=pdf.LINK_GOTO,page=offset+dst,to=to,zoom=0.0)
            else:raise ValueError(l)
            spec['from']=l['from'];todo.append((offset+p.number,spec))
    target.insert_pdf(source,links=False,annots=False)
    return todo
def links(doc):
    return [(p.number,x['kind'],x.get('page'),x.get('uri')) for p in doc for x in p.get_links()]
def bind(n,dest):
    release=root/'volumes'/('PTG-'+n+'.pdf')
    volume=json.loads(release.with_suffix('.json').read_text(encoding='utf8'))
    layout=json.loads((root/'evidence'/('volume-'+n+'.json')).read_text(encoding='utf8'))
    assert digest(release)==volume['book_sha256']==layout['sha256']
    out=dest/release.name
    if out.exists():raise FileExistsError('Use a fresh output directory.')
    dest.mkdir(parents=True,exist_ok=True)
    with pdf.open() as result,pdf.open(release) as original:
        toc=[];todo=[]
        assert len(volume['chapters'])==len(layout['chapters'])
        for row,x in zip(volume['chapters'],layout['chapters']):
            p=root/row['directory']/'paper.pdf'
            assert x['key']==row['key'] and row['pdf_sha256']==digest(p)
            with pdf.open(p) as a:
                pos=len(result)
                assert x['first']==pos+1
                todo.extend(insert(a,result,pos))
                toc.append([1,x['code']+'    '+x['title'],pos+1])
                toc.extend([[l+1,t,page+pos] for l,t,page in a.get_toc() if page>0])
                assert len(result)==x['last']
        for x in layout['chapters'][1:]:
            p=x['index_page']
            low,high=(345,380) if n=='I' else (295,435)
            hits=[w for w in result[p].get_text('words') if w[4]==x['key'] and low<w[0]<high]
            assert len(hits)==1,(x['key'],hits)
            _,t,_,b,*_=hits[0]
            todo.append((p,{'kind':pdf.LINK_GOTO,'page':x['first']-1,'to':pdf.Point(0,0),'zoom':0.0,'from':pdf.Rect(61,t-4,548,b+4)}))
        for i,l in sorted(todo,key=lambda a:a[0]):result[i].insert_link(l)
        result.set_toc(toc)
        result.set_metadata({k:original.metadata[k] for k in ['title','author','subject']})
        result.set_pagemode("UseOutlines")
        result.save(out,garbage=4,deflate=True)
        with pdf.open(out) as built:
            assert len(built)==len(original) and built.get_toc()==original.get_toc()
            assert links(built)==links(original)
            assert all(a.get_text()==b.get_text() for a,b in zip(built,original))
            print('PASS',n,len(built),'pages',len(toc),'bookmarks',len(todo),'links',flush=True)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    ap=argparse.ArgumentParser()
    ap.add_argument('out',type=Path)
    ap.add_argument('volumes',nargs='*')
    args=ap.parse_args()
    for n in args.volumes or ['I','II','III']:
        if n not in ('I','II','III'):raise SystemExit('Expected I, II or III')
        bind(n,args.out.resolve())
