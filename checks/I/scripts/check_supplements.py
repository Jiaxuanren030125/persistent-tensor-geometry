"""Recheck the English supplements and three extra derived/scale checks.
Python 3.10+ with its standard library. Run without optimization.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import json,sys,hashlib,subprocess,os,shutil
base=Path(__file__).resolve().parents[1]
out=base/'verification'/'supplements';out.mkdir(parents=True,exist_ok=True)
files=['beers/recheck','circum/variants','clouds/check','degree/probe','er/verify','grid/certify','growth/replay',
       'parts/probe','pc/ctest','rips/tiny','rips/full_pair','rips/linear',
       'audits/dyadic/check','audits/dyadic/markers','audits/sac-finite/verify']
def run(item):
    f=(base if item.startswith('audits/') else base/'english/examples')/(item+'.py')
    name=item.replace('/','-');script=f
    env=dict(os.environ);env.pop('PYTHONOPTIMIZE',None);env.pop('PYTHONPATH',None)
    if item in ('circum/variants','degree/probe'):
        w=base/'tmp'/'extra'/name;w.mkdir(parents=True,exist_ok=True)
        script=Path(shutil.copyfile(f,w/f.name))
    r=subprocess.run([sys.executable,'-B','-X','utf8',str(script)],cwd=base,env=env,
          capture_output=True,encoding='utf8',errors='replace')
    ok=r.returncode==0;kind="assertions"
    if ok and script!=f:
        kind="snapshot"
        ok=json.loads(script.with_suffix('.json').read_text(encoding='utf8'))==json.loads(f.with_suffix('.json').read_text(encoding='utf-8-sig'))
    names={'rips/full_pair':'full-pair.json','rips/linear':'linear.json','er/verify':'verified.json'}
    if ok and item in names:
        kind='stdout-JSON'
        expect=json.loads((f.parent/names[item]).read_text(encoding='utf-8-sig'))
        if item=='er/verify':expect=expect['verify']
        ok=json.loads(r.stdout)==expect
    (out/(name+'.txt')).write_text((r.stdout+r.stderr).replace(str(base),'.'),encoding='utf8')
    print('PASS' if ok else 'FAIL',item,r.stderr[-260:] if not ok else '',flush=True)
    return dict(script=f.relative_to(base).as_posix(),sha256=hashlib.sha256(f.read_bytes()).hexdigest(),exit=r.returncode,passed=ok,check=kind)
if __name__=='__main__':
    with ThreadPoolExecutor(3) as pool:results=list(pool.map(run,files))
    (out/'records.json').write_text(json.dumps(results,indent=2)+'\n',encoding='utf8')
    sys.exit(0 if all(v['passed'] for v in results) else 1)
