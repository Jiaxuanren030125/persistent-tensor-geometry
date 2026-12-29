"""Run all finite checks under this note, without changing the source project.

Python 3.10+ standard library. No floating tolerance is used when comparing JSON.
The file list is explicit so that unrelated scripts cannot become test commands.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse, hashlib, json, os, subprocess, sys, time
base=Path(__file__).resolve().parents[1]
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
tests={
'--verify':('alt_analytic','alt_analytic_cell','alt_analytic_metric','board_projection',
            'partition_metric','partition_mixed','partition_simplex','planar_independent','planar_kernel','projection_review',
            'check_jordan','ci_ring','joint_arithmetic','cyclic_distance'),
'':('four_baselines','projection','sac2','sac34','gap','grid_ranks','incidence_exact','moments','planar_pair','tetrahedron','slices','two_bars','transport','packed'),
'stdout':('sac1','check_etg','check_etg_arithmetic','check_etg_phases','check_mp_rank','symmetric_power_checks'),
'plain':('metric_examples','metric_masks','landscapes','integer_bases','equivariant_examples'),
}
items={name:mode for mode,names in tests.items() for name in names}
def run(args):
    name,mode=args
    pythonfile=base/'checks'/(name+'.py')
    datafile=pythonfile.with_suffix('.json')
    cmd=[sys.executable,'-I','-X','utf8',str(pythonfile)]
    if mode.startswith('--'):cmd.append(mode)
    if name=='check_etg_arithmetic':cmd.append('--full')
    start=time.monotonic()
    old=sha(pythonfile)
    jsha=sha(datafile) if datafile.exists() else None
    res=subprocess.run(cmd,capture_output=True,encoding='utf-8',errors='replace',cwd=base)
    ok=(res.returncode==0 and old==sha(pythonfile) and (jsha is None or jsha==sha(datafile)))
    message=''
    if mode=='stdout' and ok:
        try:
            ok=json.loads(res.stdout)==json.loads(datafile.read_text(encoding='utf-8-sig'))
            if not ok:message='Mismatched JSON.'
        except Exception as exc:
            ok,message=False,str(exc)
    elapsed=round(time.monotonic()-start,2)
    print(f"{'PASS' if ok else 'FAIL'}  {name}  {elapsed}s",message,flush=True)
    log=(res.stdout+res.stderr).replace(str(base),'.')+message
    (base/'verification'/'logs'/(name+'.txt')).write_text(log,encoding='utf-8')
    return dict(check=name,command='python -I -X utf8 checks/'+pythonfile.name+(' '+' '.join(cmd[5:]) if cmd[5:] else ''),
                passed=ok,exit_code=res.returncode,seconds=elapsed,script_sha256=old,
                certificate_sha256=jsha,comparison=mode or 'internal')
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('names',nargs='*')
    opt=parser.parse_args()
    (base/'verification'/'logs').mkdir(exist_ok=True,parents=True)
    with ThreadPoolExecutor(max_workers=max(1,min(opt.jobs,4))) as pool:
        results=list(pool.map(run,[(n,items[n]) for n in opt.names] if opt.names else sorted(items.items())))
    if not opt.names:
        (base/'verification'/'finite.json').write_text(json.dumps(dict(
            python=sys.version.split()[0],checks=results,
            passed=sum(r['passed'] for r in results)),indent=2)+'\n',encoding='utf-8')
    sys.exit(0 if all(r['passed'] for r in results) else 1)
