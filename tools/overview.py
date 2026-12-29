"""Compile and independently inspect the separate editorial reports.

No source file from a research workstation is needed by a repository user.
"""
from pathlib import Path
import sys,os,re,hashlib,json,subprocess,tempfile,shutil,argparse
from xml.sax.saxutils import escape
from PIL import Image,ImageChops
import pymupdf as pdf
base=Path(__file__).resolve().parents[1]
repo=base/'edition' if (base/'edition').is_dir() else base
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def inspect_catalog(doc):
    """Compare every subject, paper destination and Lean link with the editorial records."""
    subjects=json.loads((repo/'families/catalogue.json').read_bytes())
    records=json.loads((repo/'evidence/by-article.json').read_bytes())
    papers={r['id']:r for v in ('I','II','III') for r in
            json.loads((repo/f'volumes/PTG-{v}.json').read_bytes())['chapters']}
    base='https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/main/'
    assert len(doc)==len(subjects)+1
    toc=[[1,'Contents',1]]
    for p,s in enumerate(subjects,1):
        toc.append([1,s['subject'],p+1])
        expected=[]
        for fam in s['families']:
            k=fam['id']
            toc.append([2,k+'. '+fam['title'],p+1])
            group='families/'+k+'.md'
            expected.append(base+group)
            for row in fam['papers']:
                i=row['id']
                paper=papers[i]['directory']+'/paper.pdf'
                assert (repo/paper).is_file()
                expected.append(base+paper)
                if records[i]['lean']:
                    expected.append(base+group+'#lean-for-'+i.lower().replace('.',''))
                    assert '### Lean for '+i+'\n' in (repo/group).read_text(encoding='utf8')
        actual=[x['uri'] for x in doc[p].get_links() if x['kind']==pdf.LINK_URI]
        assert actual==expected,(p+1,set(actual)^set(expected))
        assert {x.get('page') for x in doc[p].get_links() if x['kind']!=pdf.LINK_URI}=={0}
    assert doc.get_toc()==toc
    front=[x for x in doc[0].get_links() if x['kind']==pdf.LINK_URI]
    assert all(x['uri'].startswith(base) and (repo/x['uri'][len(base):]).is_file() for x in front)
    dest=[x['page'] for x in doc[0].get_links() if x['kind']!=pdf.LINK_URI]
    assert dest==[n for n in range(1,len(subjects)+1) for _ in range(2)]+[1,1,3,0],dest

def run():
    parser=argparse.ArgumentParser()
    parser.add_argument('documents',nargs='*')
    parser.add_argument('--online',action='store_true')
    parser.add_argument('--out',type=Path)
    args=parser.parse_args()
    env=dict(os.environ,SOURCE_DATE_EPOCH='1798506000')
    guides=('Convex','Cubic')
    names=args.documents or ['Catalog','Report','ProofMap',*guides]
    info={}
    with tempfile.TemporaryDirectory(prefix='ptg-papers-') as td:
        td=Path(td)
        if os.name=='nt':
            cfg=td/'fonts.conf'
            cfg.write_text('<?xml version="1.0"?><fontconfig><dir>'+escape((Path(env['WINDIR'])/'Fonts').as_posix())+'</dir><cachedir>'+escape(td.as_posix())+'</cachedir></fontconfig>',encoding='utf8')
            env['FONTCONFIG_FILE']=str(cfg)
        for name in names:
            assert name in ('Catalog','Report','ProofMap',*guides)
            folder=repo/('guides' if name in guides else 'overview')
            d=td/name;d.mkdir()
            src=folder/(name+'.tex')
            rel=src.read_text(encoding='utf-8-sig')
            assert not re.search(r'[\u3400-\u9fff]|\\(?:pagecolor|color|cellcolor|rowcolor|definecolor|textcolor)\b|colorlinks=true|xcolor',rel),name
            shutil.copyfile(src,d/src.name)
            cmd=['tectonic','--keep-logs','--keep-intermediates','--color','never',src.name]
            if not args.online:cmd.insert(1,'-C')
            ret=subprocess.run(cmd,env=env,cwd=d,capture_output=True,encoding='utf-8',errors='replace',timeout=240)
            if ret.returncode:raise RuntimeError(name+' compile failed '+(ret.stdout+ret.stderr)[-1600:])
            log=(d/(name+'.log')).read_text(encoding='utf8',errors='replace')
            serious=re.findall(r'(?im)^.*(?:Overfull \\[hv]box|Undefined control sequence|undefined reference|reference .* undefined|undefined citations?|citation .* undefined|Missing character:|multiply defined|^!).*$',log)
            assert not serious,(name,serious[:7])
            f=d/(name+'.pdf')
            key=folder/f.name
            if args.out:
                args.out.mkdir(exist_ok=True,parents=True)
                dest=args.out/f.name
                if dest.exists():raise FileExistsError(str(dest))
                shutil.copyfile(f,dest)
            with pdf.open(f) as doc,pdf.open(key) as orig:
                assert len(doc)==len(orig)
                if name in guides:
                    assert len(doc)==1
                else:
                    assert len(doc)>1
                assert doc.get_toc()==orig.get_toc(),name
                if name=='Catalog':
                    inspect_catalog(doc)
                links=[]
                for i,p in enumerate(doc):
                    s=p.get_text()
                    for block in p.get_text('blocks'):
                        if block[1] < p.rect.height*.10 or block[3] > p.rect.height*.72:
                            assert not re.search(r'\bAI[ -]+(?:assist|generat)',block[4],re.I),(name,i+1,block[4][:75])
                    assert s==orig[i].get_text() and len(s)>60 and not re.search(r'[\u3400-\u9fff\ufffd]|\?\?',s),(name,i+1,s[:30])
                    for a in (p,orig[i]):
                        pix=a.get_pixmap(matrix=pdf.Matrix(1,1),colorspace=pdf.csRGB,annots=True,alpha=False)
                        rgb=Image.frombytes('RGB',(pix.width,pix.height),pix.samples)
                        r,g,b=rgb.split()
                        assert not ImageChops.difference(r,g).getbbox() and not ImageChops.difference(r,b).getbbox()
                        for block in a.get_text('dict',flags=0)['blocks']:
                            for line in block.get('lines',[]):
                                for span in line.get('spans',[]):
                                    if span.get('text','').strip():assert span['color']==0,(name,i+1,'text')
                        for draw in a.get_drawings():
                            for k in ('fill','color'):
                                c=draw.get(k)
                                if c:assert max(c)<.00001 or min(c)>.99999,(name,i+1,'paint')
                        for w in a.get_text('words'):
                            assert w[0]>22 and w[1]>10 and w[2]<a.rect.width-22 and w[3]<a.rect.height-10,(name,i+1,'bounds',w[:5])
                    page_links=[]
                    for l in p.get_links():
                        if l['kind']==pdf.LINK_URI:assert l['uri'].startswith('https://'),(name,l)
                        else:assert l['kind'] in [pdf.LINK_GOTO,pdf.LINK_NAMED] and 0<=l['page']<len(doc),(name,l)
                        page_links.append((l['kind'],l.get('uri'),l.get('page')))
                    assert page_links==[(x['kind'],x.get('uri'),x.get('page')) for x in orig[i].get_links()]
                    links+=page_links
                info[name]=dict(pages=len(doc),links=len(links),bookmarks=len(doc.get_toc()),source_sha256=sha(src),pdf_sha256=sha(key),
                    source_text_matches=True,monochrome_page_renders=len(doc)*2)
                print('PASS',name,info[name])
    if args.out:
        (args.out/'overview.json').write_text(json.dumps(info,indent=2)+'\n',encoding='utf8',newline='\n')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    run()
