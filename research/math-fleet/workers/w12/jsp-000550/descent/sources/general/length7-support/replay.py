from argparse import ArgumentParser
from pathlib import Path
from subprocess import run
import os, sys
p=Path(__file__).resolve().parent
parser=ArgumentParser();parser.add_argument('--gp',required=True);args=parser.parse_args()
gp=Path(args.gp).resolve()
env=dict(os.environ);lib=gp.parent.parent/'lib/x86_64-linux-gnu'
if lib.is_dir():env['LD_LIBRARY_PATH']=str(lib)+':'+env.get('LD_LIBRARY_PATH','')
for cmd,expected in [([str(gp),'-q','-s','200M',str(p/'auxiliary.gp'),str(p/'all_cells.gp')],'auxiliary.txt'),([sys.executable,str(p/'cutoff.py')],'cutoff.json'),([sys.executable,str(p/'verify.py')],'verified.json')]:
    r=run(cmd,capture_output=True,env=env,check=True)
    if r.stderr or r.stdout!=(p/expected).read_bytes():raise SystemExit('verification failed '+expected)
    print('verified',expected)
