"""Recompile individual papers into disposable folders and inspect their actual labels.

Use a Tectonic installation and a populated document bundle. This never overwrites a paper.
For the collection build we also compare the rendered text of every page using PyMuPDF.
"""
from pathlib import Path
import argparse,hashlib,json,os,re,subprocess,tempfile,sys,shutil
import pymupdf as pdf
from xml.sax.saxutils import escape
root=Path(__file__).resolve().parents[1]
repo=root/'edition' if (root/'edition').is_dir() else root
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run():
    ap=argparse.ArgumentParser()
    ap.add_argument('papers',nargs='*')
    ap.add_argument('--out',type=Path)
    ap.add_argument('--incremental',action='store_true')
    ap.add_argument('--online',action='store_true')
    args=ap.parse_args()
    env=dict(os.environ)
    env['SOURCE_DATE_EPOCH']='1798506000'
    valid=set()
    for n in ('I','II','III'):
        meta=json.loads((repo/'volumes'/('PTG-'+n+'.json')).read_text(encoding='utf8'))
        valid.add(n)
        for e in meta['chapters']:valid.update((e['id'],e['key']))
    unknown=sorted(set(args.papers)-valid)
    if unknown:ap.error('Unknown selection '+', '.join(unknown))
    records={}
    if args.incremental and args.out and args.out.exists():
        records=json.loads(args.out.read_text(encoding='utf8'))
    with tempfile.TemporaryDirectory(prefix='ptg-compile-') as td:
        td=Path(td)
        if os.name=='nt':
            cfg=td/'fonts.conf'
            cfg.write_text('<?xml version="1.0"?><fontconfig><dir>'+escape((Path(env['WINDIR'])/'Fonts').as_posix())+'</dir><cachedir>'+escape(td.as_posix())+'</cachedir></fontconfig>',encoding='utf8')
            env['FONTCONFIG_FILE']=str(cfg)
        for n in ['I','II','III']:
            meta=json.loads((repo/'volumes'/('PTG-'+n+'.json')).read_text(encoding='utf8'))
            for row in meta['chapters']:
                key=row['id']
                if args.papers and not set(args.papers).intersection([key,n,row['key']]):continue
                folder=repo/row['directory']
                src=folder/'paper.tex'
                assert sha(src)==row['source_sha256'] and sha(folder/'paper.pdf')==row['pdf_sha256']
                inputs={p.name:sha(p) for p in folder.iterdir() if p.suffix in ('.tex','.inc')}
                if key in records and records[key].get('inputs')==inputs and records[key].get('pdf_sha256')==row['pdf_sha256']:continue
                task=td/key;task.mkdir()
                for nm in inputs:shutil.copyfile(folder/nm,task/nm)
                cmd=['tectonic','--keep-intermediates','--keep-logs','--color','never','paper.tex']
                if not args.online:cmd.insert(1,'-C')
                build=subprocess.run(cmd,cwd=task,capture_output=True,env=env,encoding='utf8',errors='replace',timeout=180)
                if build.returncode:raise RuntimeError(key+' '+(build.stdout+build.stderr)[-1500:])
                log=(task/'paper.log').read_text(encoding='utf8',errors='replace')
                problems=re.findall(r'(?im)^.*(?:Overfull \\[hv]box|Undefined control sequence|undefined reference|reference .* undefined|undefined citations?|citation .* undefined|Missing character:|multiply defined|^!).*$',log)
                assert not problems,(key,problems[:4])
                aux=(task/'paper.aux').read_text(encoding='utf8',errors='replace')
                labels={a:[b,int(c)] for a,b,c in re.findall(r'\\newlabel\{([^}]+)\}\{\{([^{}]*)\}\{([0-9]+)\}',aux) if not a.endswith('@cref')}
                with pdf.open(task/'paper.pdf') as d,pdf.open(folder/'paper.pdf') as orig:
                    assert len(d)==len(orig),(key,len(d),len(orig))
                    for i,page in enumerate(d):
                        assert page.get_text()==orig[i].get_text(),(key,i,'text mismatch')
                        for l in page.get_links():
                            if l['kind']!=pdf.LINK_URI:assert 'page'in l and 0<=l['page']<len(d),(key,l)
                    rec=dict(name=row['key'],inputs=inputs,pdf_sha256=row['pdf_sha256'],pages=len(d),labels=labels)
                records[key]=rec
                if args.out:
                    args.out.parent.mkdir(parents=True,exist_ok=True)
                    args.out.write_text(json.dumps(records,sort_keys=True,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
                print('PASS',key,rec['name'],rec['pages'],len(labels),flush=True)
    print('Checked',len(records),'documents,',sum(r['pages'] for r in records.values()),'pages,',sum(len(r['labels']) for r in records.values()),'labels.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    run()
