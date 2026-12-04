"""Try screened consecutive bulk-packet regions, largest frozen cores first."""
import argparse
import json
from pathlib import Path
from subprocess import run
import sys

P=argparse.ArgumentParser(description=__doc__);P.add_argument('--screen',type=Path,required=True);P.add_argument('--count',type=int,default=32);P.add_argument('--seconds',type=int,default=15);P.add_argument('--start',type=int,default=0);P.add_argument('--directory',type=Path,required=True);args=P.parse_args()
rows=json.loads(args.screen.read_text()); viable=[]
for row in rows:
    so=row['isolated_out'];si=row['isolated_in']
    if so and si and ((so[0]-si[0])%2 or so[0]==si[0]):continue
    viable.append(row)
viable.sort(key=lambda x:(-x['fixed_arcs'],-x['arcs']))
args.directory.mkdir(exist_ok=True)
for i,row in enumerate(viable):
    if i<args.start:continue
    if i>=args.count:break
    first=row['centers'][0];last=row['centers'][-1];dest=args.directory/f'{first}-{last}.json'
    if not dest.exists():
        r=run([sys.executable,str(Path(__file__).parent/'direct_cap.py'),'--acyclic','--threads','1','--seconds',str(args.seconds),'--output',str(dest),'--packets',*map(str,row['centers'])],capture_output=True,text=True)
        if r.returncode:raise RuntimeError(r.stderr)
    result=json.loads(dest.read_text());print(i,first,last,result['hh_arcs'],result['status'],flush=True)
    if result.get('integral_assignment'):break
