"""Run ChkTeX and LaCheck on the entire English edition without mutating preprints."""
import argparse,collections,hashlib,json,os,re,shutil,subprocess
from pathlib import Path
base=Path(__file__).resolve().parents[1]
root=base/'edition' if (base/'edition').exists() else base
def run():
    p=argparse.ArgumentParser()
    p.add_argument('--texlive',type=Path,help='Optional Windows TeX Live tree with bin/windows and texmf-dist')
    p.add_argument('--out',type=Path,help='Optional output directory for default diagnostics and counts')
    p.add_argument('volumes',nargs='*')
    a=p.parse_args()
    env=dict(os.environ)
    opts=['-q','-v0']
    if a.texlive:
        bundle=a.texlive.resolve()
        env['TEXMFCNF']=str(bundle/'texmf-dist/web2c')
        cfg=bundle/'texmf-dist/chktex/chktexrc'
        assert cfg.is_file()
        env['CHKTEXRC']=str(cfg.parent)
        opts+=['-g0','-l',str(cfg)]
    def exe(name):
        return str(bundle/'bin/windows'/(name+'.exe')) if a.texlive else (shutil.which(name) or name)
    logs={}
    for vol in a.volumes or ['I','II','III']:
        chapters=json.loads((root/'volumes'/('PTG-'+vol+'.json')).read_text(encoding='utf8'))['chapters']
        for row in chapters:
            folder=root/row['directory']
            digest=hashlib.sha256((folder/'paper.tex').read_bytes()).hexdigest()
            if digest!=row['source_sha256']:raise RuntimeError('Source changed '+row['id'])
            x=logs[row['id']]=dict(key=row['key'],sha256=digest)
            for tool in ['chktex','lacheck']:
                cmd=[exe(tool),*(opts if tool=='chktex' else []),'paper.tex']
                proc=subprocess.run(cmd,cwd=folder,capture_output=True,env=env,timeout=120)
                s=proc.stdout.decode('utf8','replace').replace('\r','').strip()
                err=proc.stderr.decode('utf8','replace').strip()
                if err or proc.returncode not in ((0,1,2,3) if tool=='chktex' else (0,1)):
                    raise RuntimeError(row['id']+' '+tool+' failed '+str(proc.returncode)+' '+err[:180])
                counts=collections.Counter()
                for line in s.splitlines():
                    if tool=='chktex':
                        m=re.match(r'^.*?:[0-9]+:[0-9]+:([0-9]+):',line)
                        if not m:raise RuntimeError('Unexpected diagnostic at '+row['id']+' '+line[:120])
                        counts[m[1]]+=1
                    else:counts['messages']+=1
                x[tool]=dict(code=proc.returncode,lines=len(s.splitlines()),kinds=dict(counts))
                if a.out:
                    f=a.out/(row['id']+'.'+tool+'.log')
                    f.parent.mkdir(exist_ok=True,parents=True)
                    f.write_text(s+'\n',encoding='utf8',newline='\n')
        sl=[v for k,v in logs.items() if k.startswith(vol+'.')]
        print(vol,len(sl),'papers including guide',sum(t['chktex']['lines'] for t in sl),'ChkTeX',sum(t['lacheck']['lines'] for t in sl),'LaCheck',flush=True)
    if a.out:
        (a.out/'catalogue.json').write_text(json.dumps(logs,indent=2,sort_keys=True)+'\n',encoding='utf8',newline='\n')
    print('Reports retain the default diagnostics. Counts do not certify the mathematics.')
if __name__=='__main__':run()
