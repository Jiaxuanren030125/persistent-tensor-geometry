"""Run the finite verifiers in fresh temporary copies of the selected volumes.

This command does not write to the archive. It uses only the Python standard library.
"""
from pathlib import Path
import argparse,hashlib,json,os,shutil,subprocess,sys,tempfile
root=Path(__file__).resolve().parents[1]
if (root/'edition'/'checks').is_dir():root=root/'edition'
def get(path):return json.loads(path.read_text(encoding='utf-8-sig'))
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run():
    p=argparse.ArgumentParser()
    p.add_argument('volumes',nargs='*')
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--summary',type=Path)
    args=p.parse_args()
    if not __debug__ or sys.version_info<(3,12):raise SystemExit('Run Python 3.12 or later with assertions enabled.')
    results={}
    env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PYTHONUTF8='1',PYTHONHASHSEED='0',PYTHONIOENCODING='utf-8')
    env.pop('PYTHONOPTIMIZE',None)
    env.pop('PYTHONPATH',None)
    opts=['--jobs',str(max(1,min(4,args.jobs)))]
    art=root/'checks'
    for v in args.volumes or ['I','II','III']:
        if v not in ('I','II','III'):raise SystemExit('Expected I, II or III')
        d=art/v
        with tempfile.TemporaryDirectory(prefix='ptg-verify-') as td:
            copied=Path(td)/v
            shutil.copytree(d,copied)
            src=copied/'scripts'
            def call(n,extra):
                print('Checking',v,n,flush=True)
                subprocess.run([sys.executable,'-B','-X','utf8',str(src/n),*extra],check=True,cwd=copied,env=env)
            if v=='I':
                call('check_all.py',opts)
                call('check_supplements.py',[])
                main=get(copied/'verification/finite.json')['checks']
                extra=get(copied/'verification/supplements/records.json')
                oldmain=get(d/'verification/finite.json')['checks']
                oldextra=get(d/'verification/supplements/records.json')
                assert len(main)==len(oldmain)==39 and len(extra)==len(oldextra)==15
                assert all(x['passed'] for x in main+extra)
                assert sorted((x['check'],x['script_sha256']) for x in main)==sorted((x['check'],x['script_sha256']) for x in oldmain)
                assert sorted((x['script'],x['sha256']) for x in extra)==sorted((x['script'],x['sha256']) for x in oldextra)
                count=len(main)+len(extra)
            elif v=='II':
                data=get(d/'verification/finite.json')
                assert all(x['exit']==0 and digest(d/x['source'])==x['sha256'] and digest(d/x['transcript'])==x['transcript_sha256'] for x in data)
                call('recheck.py',['--compare',*opts])
                count=len(data)
            else:
                data=get(d/'verification/finite.json')
                assert all(x['status']=='PASS' and digest(d/x['program'])==x['program_sha256'] and digest(d/'verification/finite'/(x['label']+'.txt'))==x['transcript_sha256'] for x in data)
                call('finite.py',opts)
                count=len(data)
            results[v]=dict(recorded=count,passed=count,manifest_sha256=digest(d/'verification/finite.json'))
            if args.summary:
                args.summary.parent.mkdir(exist_ok=True,parents=True)
                args.summary.write_text(json.dumps(dict(python=sys.version.split()[0],volumes=results),sort_keys=True,indent=2)+'\n',encoding='utf8',newline='\n')
            print('PASS',v,count,flush=True)
    print('All listed checks passed',sum(x['passed'] for x in results.values()))
if __name__=='__main__':run()
