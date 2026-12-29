"""Run the stand-alone consistency checks for the PruningGrowth manuscript.
Only the Python standard library is needed. Do not use -O.
"""
from pathlib import Path
import sys,json,subprocess
root=Path(__file__).resolve().parent
if not __debug__: raise SystemExit("assertions must be enabled")
def run(p):
    r=subprocess.run([sys.executable,"-B","-I",str(root/p)],capture_output=True,
                     encoding='utf8',check=True)
    return r.stdout.strip()
result={p:run(p) for p in ('certificate.py','test_rule.py','family.py')}
expected={'test_rule.py':'Random checks 3240',
          'certificate.py':'{"F2_betti_checks": 184, "sample_differences": [[4, 5], [4, 6]]}',
          'family.py':'[(37, 1369, 16), (82, 20172, 36), (145, 126150, 64)]'}
assert expected==result
print(json.dumps(result,indent=2))
