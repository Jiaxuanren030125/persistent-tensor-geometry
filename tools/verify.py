"""Check registered bytes, linked research records and the formal evidence in this copy.

Pure Python, offline and read-only. Optional mathematical runs are separate.
"""
from pathlib import Path
import re,hashlib,json,collections,sys,argparse
from urllib.parse import unquote
root=Path(__file__).resolve().parents[1]
if (root/'edition'/'preprints').is_dir():root=root/'edition'
def load(path):return json.loads((root/path).read_text(encoding='utf-8-sig'))
def sha(path):return hashlib.sha256((root/path).read_bytes()).hexdigest()
def valid(name):
    p=Path(name)
    assert not p.is_absolute() and '..' not in p.parts and ':' not in name and '\\' not in name and name.strip()==name
    q=(root/p).resolve()
    assert q.is_relative_to(root.resolve()) and q.is_file() and not (root/p).is_symlink(),name
    return p
def files():
    safe=set()
    for line in (root/'SHA256SUMS').read_text(encoding='ascii').splitlines():
        h,k=line.split('  ',1)
        assert re.fullmatch('[0-9a-f]{64}',h) and k not in safe,k
        valid(k)
        assert sha(k)==h,'Checksum mismatch for '+k
        safe.add(k)
    print('Checksums',len(safe),'files')
    return safe
def index():
    keys={}
    articles=[]
    for v in ('I','II','III'):
        rec=load('volumes/PTG-'+v+'.json')
        assert rec['book_sha256']==sha('volumes/PTG-'+v+'.pdf')
        start=1
        for row in rec['chapters']:
            assert row['pages'][0]==start
            start=row['pages'][1]+1
            p=row['directory']
            assert row['source_sha256']==sha(p+'/paper.tex') and row['pdf_sha256']==sha(p+'/paper.pdf'),p
            assert row['id'] not in keys
            keys[row['id']]=row
            if row['key']!='Introduction':articles.append(row['id'])
        assert start==rec['pages']+1
        print('Volume',v,len(rec['chapters'])-1,'articles',rec['pages'],'pages')
    counts=load('evidence/contribution-counts.json')['All']
    ledger=load('evidence/contributions.json')
    assert set(q['article'] for q in ledger)==set(articles)
    assert len(set(q['entry'] for q in ledger))==len(ledger)
    for q in ledger:
        assert q['included']==(q['classification'] in ('independent','transfer'))
        row=keys[q['article']]
        assert q['source']==row['key'] and q['anchors'],q['entry']
        for a in q['anchors']:
            assert 1<=a['page']<=row['pages'][1]-row['pages'][0]+1,(q['entry'],a)
    assert sum(q['included'] for q in ledger)==counts['selected']
    assert len(articles)==counts['papers']
    questions=load('evidence/public-questions.json')
    assert all(set(q['papers'])<=set(articles) and q['url'].startswith('https://') for q in questions)
    print('Selected entries',counts['selected'],'public-question records',len(questions))
    labels=load('evidence/labels.json')
    lint=load('evidence/lint/catalogue.json')
    assert set(labels)==set(lint)==set(keys)
    for n,r in keys.items():
        assert r['key']==labels[n]['name']==lint[n]['key'],n
        assert r['source_sha256']==labels[n]['inputs']['paper.tex']==lint[n]['sha256'],n
        assert r['pdf_sha256']==labels[n]['pdf_sha256'],n
        for name,h in labels[n]['inputs'].items():assert sha(r['directory']+'/'+name)==h,(n,name)
    for q in ledger:
        for a in q['anchors']:
            if a['label'] is not None:
                assert labels[q['article']]['labels'][a['label']]==[a['number'],a['page']],q['entry']
    table=load('evidence/by-article.json')
    assert set(table)==set(articles)
    catalog=load('lean/modules.json')['modules']
    for art,v in table.items():
        assert all(n in catalog for n in v['lean']),art
        for program in v['checks']:valid(program)
    print('Source and page anchors',sum(len(q['anchors']) for q in ledger))
    run=load('evidence/replays.json')
    assert set(run['volumes'])=={'I','II','III'}
    for v in run['volumes']:
        x=run['volumes'][v]
        p='checks/'+v+'/verification/finite.json'
        assert sha(p)==x['manifest_sha256'],v
        t=load(p)
        n=(len(t['checks'])+len(load('checks/I/verification/supplements/records.json'))) if v=='I' else len(t)
        assert n==x['passed']==x['recorded'],v
    print('Finite replay records',sum(v['passed'] for v in run['volumes'].values()))
    extra=load('evidence/auxiliary.json')
    assert len(extra)==3
    for e in extra:
        valid(e['program'])
        assert e['sha256']==sha(e['program']) and e['exit']==0 and e['output'].strip()
    print('Ancillary programs',len(extra))
    if (root/'overview').is_dir():
        details=load('evidence/overview.json')
        assert set(details)=={'Catalog','Report','ProofMap','Convex','Cubic'}
        for stem,a in details.items():
            directory='guides/' if stem in ('Cubic','Convex') else 'overview/'
            assert a['source_sha256']==sha(directory+stem+'.tex') and a['pdf_sha256']==sha(directory+stem+'.pdf')
            assert a['monochrome_page_renders']==2*a['pages'] and a['source_text_matches']
        print('Editorial companions', {k:v['pages'] for k,v in details.items()})
        refs=load('evidence/proof-lines.json')
        for family in refs:
            for row in family['entries']:
                assert (root/row['lean']).read_text(encoding='utf-8-sig').splitlines()[row['number']-1].strip()==row['first']
                valid(row['evidence'])
        print('Companion Lean line references',sum(len(f['entries']) for f in refs))
    for v in ('I','II','III'):
        a=load('evidence/layout-'+v+'.json')
        assert a['book_sha256']==sha('volumes/PTG-'+v+'.pdf') and a['monochrome_page_renders']==2*a['pages'],v
def formal():
    idx=load('lean/modules.json')
    assert set(idx['modules'])=={t for group in idx['groups'].values() for t in group}
    mod=idx['modules']
    listed={m['file'] for m in mod.values()}
    present={p.relative_to(root).as_posix() for p in (root/'lean/src').rglob('*.lean')}
    assert listed==present,(sorted(listed-present),sorted(present-listed))
    for key,m in mod.items():
        assert sha(m['file'])==m['sha256'],key
        t=(root/m['log']).read_text(encoding='utf8')
        assert m['sha256'] in t and 'replaying '+m['module'] in t,key
        ax=re.findall(r'depends on axioms:\s*\[(.*?)\]',t,re.S)
        assert len(ax)+t.count('does not depend on any axioms')==m['reports'],key
        assert {x.strip() for s in ax for x in s.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'},key
        assert 'sorryAx' not in t
        names=re.findall(r"(?m)^'(.+?)' (?:depends on axioms:|does not depend on any axioms)",t)
        assert names==m['checked_declarations'] and len(names)==m['reports'],key
    for p,h in load('lean/support.json')['files'].items():assert sha('lean/'+p)==h,p
    for name,lst in idx['groups'].items():
        seen=set()
        for key in lst:
            m=mod[key]
            assert m['module'] not in seen,(name,'duplicate',m['module'])
            assert all(dep in seen or dep.split('.')[0] in ('Init','Mathlib','TDA','Batteries','Std','Lean') for dep in m['imports']),(key,m['imports'])
            seen.add(m['module'])
    for v,a in idx['counts'].items():
        part=[r for k,r in mod.items() if k.startswith(v+'/')]
        assert a['modules']==len(part)
        assert a['lines']==sum(r['lines'] for r in part)
        assert a['reports']==sum(r['reports'] for r in part)
    report=(root/'evidence/replay-20261229.txt').read_text(encoding='utf8').splitlines()
    expected=[g+'\tPASS '+key+' '+str(mod[key]['reports'])
              for g,seq in idx['groups'].items() for key in seq]
    assert report==expected,'Group replay record differs from the source register'
    print('Registered Lean files',len(mod),'dependency reports',sum(m['reports'] for m in mod.values()),'support files',len(load('lean/support.json')['files']))
    print('Recorded compilation and replay steps',len(report),'groups',len(idx['groups']))
def links():
    bad=[]
    n=0
    for f in root.rglob('*.md'):
        if '.git' in f.parts or '.lake' in f.parts:continue
        s=f.read_text(encoding='utf-8-sig')
        s=re.sub(r'(?ms)^(?:~~~|.{0,0}\x60\x60\x60)[^\n]*\n.*?^(?:~~~|\x60\x60\x60)\s*$','',s)
        for m in re.finditer(r'\[[^\n\]]+\]\(([^()\s]+)\)',s):
            target=unquote(m[1].split('#')[0])
            if not target or target.startswith(('https:','http:','mailto:')):continue
            if not re.search(r'\.(?:lean|md|txt|pdf|tex|json|log|csv|py|tsv|zip|ps1|toml|gz)$|/|^[A-Z.]+$',target):continue
            p=(f.parent/target).resolve()
            if not p.is_relative_to(root.resolve()) or not p.exists():bad.append((f.relative_to(root).as_posix(),target[:125]))
            n+=1
    assert not bad,(len(bad),bad[:20])
    print('Relative Markdown references',n)
def main():
    if not __debug__:raise SystemExit('Run without -O')
    p=argparse.ArgumentParser()
    p.add_argument('--strict',action='store_true',help='Reject any extra files except the Git metadata directory')
    args=p.parse_args()
    registered=files()
    if args.strict:
        actual=set()
        for f in root.rglob('*'):
            if f.relative_to(root).parts[0]=='.git':continue
            assert not f.is_symlink(),f
            if f.is_file():actual.add(f.relative_to(root).as_posix())
        assert actual==registered|{'SHA256SUMS'},('Check inventory',sorted(actual-registered-{'SHA256SUMS'})[:10])
        print('Exact file inventory verified')
    index()
    import runpy
    runpy.run_path(str(root/'tools/families.py'))['run']()
    runpy.run_path(str(root/'tools/statements.py'))['run']()
    formal()
    links()
    print('Integrity checks passed. Mathematical proofs require separate review.')
if __name__=='__main__':main()
