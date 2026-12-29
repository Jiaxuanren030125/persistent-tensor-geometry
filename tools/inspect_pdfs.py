"""Pixel, link and source checks on the English manuscript collection."""
from pathlib import Path
from hashlib import sha256
import json,re,sys,hashlib
import pymupdf as pdf
from PIL import Image, ImageChops
base=Path(__file__).resolve().parents[1]
repo=base/'edition' if (base/'edition').is_dir() else base
data=repo/'volumes'
def sha(p):return sha256(p.read_bytes()).hexdigest()
def verify(page,k):
    pix=page.get_pixmap(matrix=pdf.Matrix(.9,.9),colorspace=pdf.csRGB,annots=True,alpha=False)
    im=Image.frombytes('RGB',(pix.width,pix.height),pix.samples)
    r,g,b=im.split()
    assert not ImageChops.difference(r,g).getbbox() and not ImageChops.difference(r,b).getbbox(),(k,page.number,'color pixels')
    for block in page.get_text('dict',flags=0)['blocks']:
        for line in block.get('lines',[]):
            for span in line.get('spans',[]):
                if span.get('text','').strip():assert span['color']==0,(k,page.number,'text',span['color'])
    for elem in page.get_drawings():
        for key in ('fill','color'):
            value=elem.get(key)
            if value is not None:assert all(abs(v)<1e-5 for v in value) or all(abs(v-1)<1e-5 for v in value),(k,page.number,value)
    for block in page.get_text('blocks'):
        if block[1]<page.rect.height*.10 or block[3]>page.rect.height*.72:
            assert not re.search(r'\bAI[ -]+(?:assist|generat)',block[4],re.I),(k,page.number+1)
    text=page.get_text()
    assert len(text)>18 and not re.search('[\u3400-\u9fff\ufffd]|[?][?]',text),(k,page.number,text[:70])
    for link in page.get_links():
        if link['kind']==pdf.LINK_URI:
            assert link['uri'].startswith(('http://','https://','mailto:')),(k,link['uri'])
        elif link['kind'] in [pdf.LINK_GOTO,pdf.LINK_NAMED]:
            assert 0<=link['page']<len(page.parent),(k,page.number,link)
        else:raise ValueError(link)
    return text
def check(number):
    name='PTG-'+number
    rec=json.loads((data/(name+'.json')).read_text(encoding='utf8'))
    fp=data/(name+'.pdf')
    assert sha(fp)==rec['book_sha256']
    with pdf.open(fp) as doc:
        assert len(doc)==rec['pages']
        n=0
        for row in rec['chapters']:
            sub=repo/row['directory']
            assert sha(sub/'paper.tex')==row['source_sha256']
            assert sha(sub/'paper.pdf')==row['pdf_sha256']
            assert n+1==row['pages'][0]
            with pdf.open(sub/'paper.pdf') as single:
                assert n+len(single)==row['pages'][1]
                for p in single:
                    assert verify(p,row['id'])==verify(doc[n],name),(row,n)
                    n+=1
                print(row['id'],n,flush=True)
        assert n==len(doc)
        log={'name':name,'pages':len(doc),'monochrome_page_renders':n*2,'articles':len(rec['chapters'])-1,'bookmarks':len(doc.get_toc()),'verified_book_links':sum(len(p.get_links()) for p in doc),'book_sha256':sha(fp)}
    path=repo/'evidence'/('layout-'+number+'.json')
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(log,indent=2)+'\n',encoding='utf8',newline='\n')
    print(log,flush=True)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required for rendering checks')
    for n in (sys.argv[1:] or ['I','II','III']):check(n)
