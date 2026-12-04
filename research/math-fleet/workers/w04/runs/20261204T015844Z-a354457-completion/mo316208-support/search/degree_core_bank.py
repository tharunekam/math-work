"""Replay physically different degree99 cores using exact unbounded-arity direct residual equations."""
import argparse,json,time
from pathlib import Path
from degree_residual_sat import compute
p=argparse.ArgumentParser();p.add_argument('folder',type=Path);p.add_argument('--seconds',type=int,default=150);p.add_argument('--each',type=int,default=6);args=p.parse_args()
rows=[]
for l in (args.folder/'rows.txt').read_text().splitlines()[1:]:
 k,n,*v=map(int,l.split());rows.append(list(zip(v[::2],v[1::2])))
start=time.monotonic()
with (args.folder/'diverse-direct.jsonl').open('w')as log:
 seen=set()
 for line in (args.folder/'diverse.jsonl').read_text().splitlines():
  r=json.loads(line);core=r['rows'];key=frozenset(core)
  if key in seen:continue
  seen.add(key)
  stats,full=compute(core,rows,args.each,'g4');print(json.dumps(stats),file=log,flush=True)
  if full:
   (args.folder/'diverse-direct.full.json').write_text(json.dumps(full)+'\n');print('FULL',full['cycle_sizes']);break
  if time.monotonic()-start>=args.seconds:break
