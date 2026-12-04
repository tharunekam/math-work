"""Rebuild all three levels of evidence for the abstract ternary-induction barrier."""
from pathlib import Path
import hashlib
import subprocess
import sys
from tempfile import TemporaryDirectory
ROOT=Path(__file__).resolve().parent
def sha(x):return hashlib.sha256(x).hexdigest()
def exact(argv,name):
    res=subprocess.run(argv,cwd=ROOT,check=True,capture_output=True)
    expected=(ROOT/name).read_bytes()
    if res.stdout!=expected:raise SystemExit(name+' mismatch')
    print(name,sha(expected))
def main():
    for name in ['ternary_countermodels','ternary_local_adaptation','ternary_local_lift']:
        exact([sys.executable,str(ROOT/(name+'.py'))],name+'.json')
    with TemporaryDirectory() as d:
        exe=Path(d)/'check'
        subprocess.run(['c++','-std=c++17','-O2',str(ROOT/'ternary_triangle_local.cpp'),'-o',str(exe)],check=True)
        exact([str(exe),'3'],'ternary_triangle_local.txt')
    print('PASS. Strict abstract metrics; local Q3 triangle models only in the depth-stretched family.')
if __name__=='__main__':main()
