"""Replay one group, or all groups. The current directory need not be the project root.
Install the exact Lean toolchain, materialize the mathlib cache and build TDA.General.Main first.
"""
import argparse,hashlib,json,os,re,shutil,subprocess,sys,tempfile
from pathlib import Path
base=Path(__file__).resolve().parent
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('groups',nargs='*')
    ap.add_argument('--provider',type=Path,help='A separate Lake root with the same pinned mathlib and public TDA library')
    ap.add_argument('--list',action='store_true')
    args=ap.parse_args()
    index=json.loads((base/'modules.json').read_text(encoding='utf8'))
    if args.list:
        print('\n'.join(index['groups']))
        return
    groups=args.groups or list(index['groups'])
    if not __debug__:raise SystemExit('Run with assertions enabled')
    provider=(args.provider or base).resolve()
    env=dict(os.environ)
    env['PATH']=str(Path.home()/'.elan/bin')+os.pathsep+env.get('PATH','')
    env['LEAN_NUM_THREADS']='2'
    lake=shutil.which('lake',path=env['PATH'])
    if not lake:raise SystemExit('lake not installed')
    if (provider/'lean-toolchain').read_text(encoding='utf8').strip()!=index['toolchain']:raise SystemExit('Wrong toolchain')
    packages=json.loads((provider/'lake-manifest.json').read_text(encoding='utf-8-sig'))['packages']
    if next(x['rev'] for x in packages if x['name']=='mathlib')!=index['mathlib']:raise SystemExit('Wrong mathlib')
    unknown=set(groups)-set(index['groups'])
    if unknown:raise SystemExit('Unknown groups '+', '.join(sorted(unknown)))
    if any(t.split('.')[0]=='TDA' for gn in groups for ident in index['groups'][gn] for t in index['modules'][ident]['imports']):
        refs=json.loads((base/'support.json').read_text(encoding='utf8'))['files']
        for p,h in refs.items():
            if hashlib.sha256((provider/p).read_bytes()).hexdigest()!=h:raise SystemExit('Support source changed '+p)
    # Resolve the pinned environment once. Locating mathlib early matters for
    # repeated kernel-checker launches on Windows.
    env.pop('LEAN_PATH',None)
    probe="import os,json;print(json.dumps([os.environ['LEAN_SYSROOT'],os.environ['LEAN_PATH']]))"
    home,paths=json.loads(subprocess.check_output([lake,'env',sys.executable,'-c',probe],cwd=provider,env=env,encoding='utf8'))
    home=Path(home).resolve()
    env['LEAN_SYSROOT']=str(home)
    roots=[(provider/Path(p)).resolve() for p in paths.split(os.pathsep) if p]
    tool=home/'bin'
    mathlib=[p for p in roots if p.as_posix().lower().endswith('/mathlib/.lake/build/lib/lean')]
    std=home/'lib'/'lean'
    if len(mathlib)!=1 or std not in roots:raise SystemExit('Could not locate the pinned mathlib and toolchain roots.')
    front=[mathlib[0],std]
    suffix='.exe' if os.name=='nt' else ''
    version=subprocess.check_output([str(tool/('lean'+suffix)),'--version'],env=env,cwd=provider,encoding='utf8')
    if 'version 4.32.0,' not in version:raise SystemExit('Unexpected Lean compiler')
    for g in groups:
        with tempfile.TemporaryDirectory(prefix='ptg-lean-') as td:
            build=Path(td)
            for key in index['groups'][g]:
                n=index['modules'][key]['module'].replace('.','/')
                if any((p/(n+'.olean')).exists() for p in front):raise SystemExit('A pinned import shadows '+n)
            env['LEAN_PATH']=os.pathsep.join(map(str,front+[build]+[p for p in roots if p not in front]))
            def run(*cmd):
                r=subprocess.run([str(tool/(cmd[0]+suffix)),*map(str,cmd[1:])],env=env,cwd=provider,capture_output=True,encoding='utf8',errors='replace')
                out=r.stdout+r.stderr
                if r.returncode or re.search(r'\b(sorryAx|error|warning)\b',out):
                    raise RuntimeError(' '.join(map(str,cmd))+'\n'+out)
                return out
            for key in index['groups'][g]:
                rec=index['modules'][key]
                src=base.parent/rec['file']
                name=rec['module']
                if hashlib.sha256(src.read_bytes()).hexdigest()!=rec['sha256']:raise SystemExit('Source changed '+str(src))
                dest=build/(name.replace('.','/')+'.olean')
                dest.parent.mkdir(exist_ok=True,parents=True)
                out=run('lean','-j','2','-R',src.parents[name.count('.')],'-o',dest,src)
                deps=re.findall(r'depends on axioms:\s*\[(.*?)\]',out,re.S)
                allowed={'propext','Classical.choice','Quot.sound'}
                if not {x.strip() for s in deps for x in s.split(',') if x.strip()}.issubset(allowed):raise SystemExit('Unexpected axiom '+name)
                n=len(deps)+out.count('does not depend on any axioms')
                if n!=rec['reports']:raise SystemExit('Unexpected report count '+name)
                declarations=re.findall(r"(?m)^'(.+?)' (?:depends on axioms:|does not depend on any axioms)",out)
                if declarations!=rec['checked_declarations']:raise SystemExit('Unexpected declarations '+name)
                if 'replaying '+name not in run('leanchecker','-v',name):raise SystemExit('No replay marker for '+name)
                print('PASS',key,n,flush=True)
if __name__=='__main__':main()
