"""Replay the released finite verifications in isolated copies using the standard library."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,as_completed
import sys,os,subprocess,shutil,tempfile,json,argparse,hashlib,time,re
base=Path(__file__).resolve().parent.parent
rec=base/'verification'/'finite'
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def selected():
    candidates=[*base.glob("research/*/verify.py"),*base.glob("review/*/*.py"),*base.glob("lab/*/verify.py"),
                *base.glob("threads/04/*check.py"),*base.glob("threads/05/check.py"),*base.glob("threads/06/verify.py"),*base.glob("research/Gapped/coordinate_checks.py"),*base.glob("research/HookLean/check_cells.py"),*base.glob("research/ThinLean/examples.py"),*base.glob("research/SignedLean/examples.py")]
    return sorted({p for p in candidates if (p.parent.name not in {'FreeUpper','FreeLower','UniversalRanks','BinaryGraph','BinarySelector','ThreeGlobal','BettiExtreme','NormalizedConstant'} or p.name=='verify.py') and (not p.parent.name.endswith('Lean') or p.parent.name in {'OrbitLean','FlagLean'} or p.name=='check_cells.py' or (p.parent.name in {'ThinLean','SignedLean'} and p.name=='examples.py')) and p.name not in {'replay.py','typeset.py','build.py','render.py'}})
def normalize(b):
    s=b.decode('utf-8','replace').replace('\r','').strip()
    return re.sub('Ran ([0-9]+) tests? in [0-9.]+s',r'Ran \1 tests',s)+'\n'
def trial(p,output):
    rel=p.relative_to(base).as_posix()
    label=rel[:-3].replace('/','-')
    begin=time.monotonic()
    env=dict(os.environ,PYTHONHASHSEED='0',PYTHONUTF8='1',PYTHONDONTWRITEBYTECODE='1',PYTHONIOENCODING='utf-8')
    cmd=[sys.executable,'-B',p.name]+(['--compare'] if rel=='threads/06/verify.py' else ['--all'] if rel=='review/FreeUpper/verify.py' else [])
    with tempfile.TemporaryDirectory(prefix='ptg-check-') as d:
        d=Path(d)
        for src in p.parent.iterdir():
            if src.suffix in ('.py','.json','.csv','.gz') and src.is_file():shutil.copyfile(src,d/src.name)
            if src.name=='examples' and src.is_dir():shutil.copytree(src,d/src.name)
        cp=subprocess.run(cmd,cwd=d,capture_output=True,timeout=3600,env=env)
        checksum=digest(d/p.name)
    delta=time.monotonic()-begin
    s=normalize(cp.stdout)
    if cp.stderr:s+='[stderr]\n'+normalize(cp.stderr)
    path=output/(label+'.txt')
    path.write_text(s,encoding='utf8',newline='\n')
    status='PASS' if cp.returncode==0 and checksum==digest(p) else 'FAIL'
    return dict(program=rel,label=label,args=cmd[3:],code=cp.returncode,program_sha256=checksum,transcript_sha256=digest(path),status=status,seconds=round(delta,3))
def main():
    if not __debug__:raise RuntimeError('Assertions must be enabled.')
    parser=argparse.ArgumentParser()
    parser.add_argument('--jobs',type=int,default=3)
    parser.add_argument('--record',action='store_true')
    parser.add_argument('--new',action='store_true')
    parser.add_argument('--only',default='')
    args=parser.parse_args()
    if args.new and not args.record:parser.error('--new requires --record')
    previous=base/'verification/finite.json'
    save={r['program']:r for r in (json.loads(previous.read_text(encoding='utf8')) if previous.exists() else [])}
    if not args.record and not previous.is_file():raise RuntimeError('Missing manifest')
    todo=[p for p in selected() if args.only.lower() in p.relative_to(base).as_posix().lower()]
    if not args.record:todo=[p for p in todo if p.relative_to(base).as_posix() in save]
    if args.only and not todo:parser.error('No registered program matches '+args.only)
    if args.new:todo=[p for p in todo if save.get(p.relative_to(base).as_posix(),{}).get('program_sha256')!=digest(p) or save.get(p.relative_to(base).as_posix(),{}).get('status')!='PASS' or (p.relative_to(base).as_posix()=='review/FreeUpper/verify.py' and save.get('review/FreeUpper/verify.py',{}).get('args')!=['--all'])]
    if not args.record and not args.only:assert len(todo)==len(save)
    err=[]
    with tempfile.TemporaryDirectory(prefix='ptg-transcripts-') as temp:
        out=rec if args.record else Path(temp)
        out.mkdir(exist_ok=True,parents=True)
        with ThreadPoolExecutor(args.jobs) as ex:
            for f in as_completed([ex.submit(trial,p,out) for p in todo]):
                r=f.result();key=r['program']
                match=args.record or all(r[x]==save[key][x] for x in ('program_sha256','transcript_sha256','code'))
                if not match or r['status']!='PASS':err.append(key)
                if args.record:
                    save[key]=r
                    previous.write_text(json.dumps([save[k] for k in sorted(save)],indent=2)+'\n',encoding='utf8')
                print(r['status'],key,r['seconds'],'changed' if not match else '',flush=True)
    print(f'{len(todo)} executed. {len(save)} recorded. Failures {err}',flush=True)
    return int(bool(err))
if __name__=='__main__':raise SystemExit(main())
