"""Re-run selected finite experiments. Python 3.12, standard library.
Usage: python scripts/recheck.py [--jobs 3] [--only Phases/..] [--compare]
No internet, package installation or changes to third-party sources.
"""
from pathlib import Path
import os,sys,json,re,hashlib,subprocess,concurrent.futures,time,argparse
base=Path(__file__).resolve().parents[1]
out=base/'verification'/'replays'
record=base/'verification'/'finite.json'
tasks={
'checks': 'phases witness_size return_loss line_products',
'articles/TreeCounts':'verify deck_checks check_signs',
'lab':'test_loss test_stabilization',
'finalcheck/Arithmetic':'arithmetic_spotchecks',
'finalcheck/Inclusion':'independent fibre',
'finalcheck/Phases':'phase_test',
'finalcheck/Small':'check four',
'finalcheck/Windows':'check_windows',
'finalcheck/Stabilization':'check check_signed',
'threads/09':'check',
'articles/Cochains':'verify_cochains',
'articles/Dimension':'verify',
'articles/Graphs/checks':'check_line validate verify_costs run_line stress',
'articles/Inclusion':'verify_bounds verify_incidence',
'articles/Lattice':'verify',
'articles/Line':'test_line check_trees check_hardness reconstruct',
'articles/Precision':'checks cut_budget cut_adaptive',
'articles/Primes':'verify torsion',
'articles/Progressions':'verify',
'articles/Quadratic':'verify count count:--four',
'articles/RankFibres':'verify check_frames check_mask',
'articles/Selmer':'verify',
'articles/Small':'verify thick',
'articles/Staircase':'verify geometry',
'articles/Triple':'verify',
'articles/Width':'verify',
'articles/Words':'verify verify_cloud verify_matrices',
'audits/gh-universal':'check',
'audits/inverse':'verify barcode_check polyhedral',
'audits/lowdim':'verify',
'audits/present':'verify paths triples',
'audits/sheaves':'verify',
'audits/universality':'profiles strips triple',
'review/factor3':'staggered asymmetric twoports',
'review/homotopy':'check extra',
'review/line':'hardness exact_checks',
'review/localgaps':'verify windows',
'review/plane':'test_plane test_cuts',
'review/present':'path_stress stress',
'review/size':'strip_check verify',
'review/tiles':'verify',
'threads/04':'check',
'threads/05':'verify',
'threads/06':'rips_square:--rebuild verify',
}
helpers={
'lab':'return_loss stabilization',
'articles/Graphs/checks':'line_decide',
'articles/Line':'caterpillar exact_line',
'review/plane':'plane',
'threads/04':'tree_match spine_match profiles tree_threshold graph_threshold',
'threads/05':'wire',
}
def known_files():
    files=set()
    for k,vs in [*tasks.items(),*helpers.items()]:
        for v in vs.split():
            files.add(base/k/(v.split(':')[0]+'.py'))
        for p in (base/k).glob('*'):
            if p.is_file() and p.suffix.lower() in {'.json','.txt','.gz','.csv','.dat'} and p.name not in {'pdf-check.json'}:files.add(p)
    return sorted(files)
def sub(a):
    k,v=a
    name,*args=v.split(':')
    path=base/k/(name+'.py')
    label=k+'/'+v;dest=out/(re.sub(r'[^a-zA-Z0-9_]+','-',label)+'.log')
    assert path.is_file(),path
    env=os.environ.copy();env['PYTHONHASHSEED']='0';env['PYTHONUTF8']='1';env.pop('PYTHONOPTIMIZE',None)
    before=time.perf_counter()
    proc=subprocess.run([sys.executable,'-B',path.name,*args],cwd=path.parent,env=env,capture_output=True,timeout=1200)
    data=(proc.stdout+proc.stderr).replace(b'\r\n',b'\n')
    elapsed=time.perf_counter()-before
    info=dict(test=label,exit=proc.returncode,source=path.relative_to(base).as_posix(),sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
       transcript=dest.relative_to(base).as_posix(),transcript_sha256=hashlib.sha256(data).hexdigest(),bytes=len(data))
    if cfg.compare:
        info['matches']=dest.exists() and dest.read_bytes()==data
    else:dest.write_bytes(data)
    print('PASS' if not proc.returncode else 'FAIL',label,round(elapsed,2),'DIFF' if not info.get('matches',True) else '',flush=True)
    if proc.returncode:print(data[-800:].decode('utf8','replace'),flush=True)
    return info
if __name__=="__main__":
    assert __debug__
    parser=argparse.ArgumentParser();parser.add_argument('--only',default='');parser.add_argument('--jobs',type=int,default=3);parser.add_argument('--compare',action='store_true')
    cfg=parser.parse_args();out.mkdir(exist_ok=True,parents=True)
    todo=[(k,v) for k,vs in tasks.items() for v in vs.split() if cfg.only in k+'/'+v]
    assert todo
    with concurrent.futures.ThreadPoolExecutor(max_workers=cfg.jobs)as pool:result=list(pool.map(sub,todo))
    if not cfg.compare:
        if cfg.only:
            prev=json.loads(record.read_text('utf8')) if record.is_file() else []
            result=[d for d in prev if d['test'] not in {x['test'] for x in result}]+result
        record.write_text(json.dumps(sorted(result,key=lambda r:r['test']),indent=2)+'\n',encoding='utf8')
    failures=[d['test'] for d in result if d['exit'] or not d.get('matches',True)]
    print('tests',len(result),'failed',len(failures),failures,flush=True)
    sys.exit(bool(failures))
