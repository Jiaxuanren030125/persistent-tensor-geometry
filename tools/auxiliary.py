"""Verify three supplemental checks in fresh directories. No third-party libraries or downloads."""
from pathlib import Path
import hashlib,sys,os,json,subprocess,tempfile,shutil,argparse
root=Path(__file__).resolve().parents[1]
if (root/'edition').is_dir():root=root/'edition'
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def check():
    ap=argparse.ArgumentParser()
    ap.add_argument('--record',type=Path)
    args=ap.parse_args()
    env=dict(os.environ,PYTHONUTF8='1',PYTHONIOENCODING='utf-8',PYTHONDONTWRITEBYTECODE='1',PYTHONHASHSEED='0')
    env.pop('PYTHONOPTIMIZE',None);env.pop('PYTHONPATH',None)
    records=[]
    for script in ['I/audits/beers-ref/radii.py','II/threads/07/verify.py','extra/RankEleven.py']:
        src=root/'checks'/script
        with tempfile.TemporaryDirectory(prefix='ptg-extra-') as temp:
            d=Path(temp)
            shutil.copyfile(src,d/src.name)
            if src.with_suffix('.json').exists():shutil.copyfile(src.with_suffix('.json'),d/src.with_suffix('.json').name)
            c=subprocess.run([sys.executable,'-B',src.name],cwd=d,env=env,capture_output=True,encoding='utf8',errors='replace',timeout=600)
            if c.returncode:raise RuntimeError(script+' '+c.stderr[-700:])
            t=c.stdout.strip().replace('\r','')
            assert t and not c.stderr and sha(src)==sha(d/src.name)
            records.append(dict(program='checks/'+script,sha256=sha(src),output=t,exit=0))
            print('PASS',script,flush=True)
    if args.record:
        args.record.parent.mkdir(parents=True,exist_ok=True)
        args.record.write_text(json.dumps(records,indent=2)+'\n',encoding='utf8',newline='\n')
    else:
        expected=json.loads((root/'evidence/auxiliary.json').read_bytes())
        assert expected==records
        print('All three supplemental results match.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required.')
    check()
