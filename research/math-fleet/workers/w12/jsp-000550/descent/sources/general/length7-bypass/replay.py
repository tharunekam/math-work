from argparse import ArgumentParser
from pathlib import Path
from subprocess import run
import os,sys
p=Path(__file__).resolve().parent
ap=ArgumentParser();ap.add_argument('--gp',required=True);arg=ap.parse_args()
gp=Path(arg.gp).resolve();env=dict(os.environ);lib=gp.parent.parent/'lib/x86_64-linux-gnu'
if lib.is_dir():env['LD_LIBRARY_PATH']=str(lib)+':'+env.get('LD_LIBRARY_PATH','')
for cmd,expected in [([sys.executable,str(p/'prym.py')],'prym.json'),([sys.executable,str(p/'lines.py')],'lines.json'),([str(gp),'-q',str(p/'ramification.gp')],'ramification.txt'),([str(gp),'-q',str(p/'branch.gp')],'branch.txt')]:
    r=run(cmd,capture_output=True,env=env,check=True)
    if r.stderr or r.stdout!=(p/expected).read_bytes():raise SystemExit('failed '+expected)
    print('verified',expected)
