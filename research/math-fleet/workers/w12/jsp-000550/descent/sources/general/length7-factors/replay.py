from argparse import ArgumentParser
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os, sys
p=Path(__file__).resolve().parent
ap=ArgumentParser();ap.add_argument('--gp',required=True);arg=ap.parse_args()
gp=Path(arg.gp).resolve();env=dict(os.environ);lib=gp.parent.parent/'lib/x86_64-linux-gnu'
if lib.is_dir():env['LD_LIBRARY_PATH']=str(lib)+':'+env.get('LD_LIBRARY_PATH','')
def check(cmd,expected,stdin=None):
    r=run(cmd,input=stdin,capture_output=True,env=env,check=True)
    if r.stderr or r.stdout!=(p/expected).read_bytes():raise SystemExit('failed '+expected)
    print('verified',expected)
check([str(gp),'-fq',str(p/'primitive.gp')],'primitive.txt')
with TemporaryDirectory() as t:
    exe=str(Path(t)/'count')
    run(['c++','-O3','-std=c++17',str(p/'count.cpp'),'-o',exe],check=True)
    check([exe],'counts.txt',(p/'primitive.txt').read_bytes())
check([sys.executable,str(p/'analyze.py')],'factors.json')
check([sys.executable,str(p/'absolute.py')],'absolute.json')
