"""Grow the mixed fourth-neighbor search until every new marked five-label chart has been checked."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import time

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--root',type=Path,default=Path('.'))
p.add_argument('--work',type=Path,required=True)
p.add_argument('--native',type=Path,required=True)
p.add_argument('--q',type=int,required=True)
p.add_argument('--limit',type=int,required=True,help='Maximum number of successive fresh generations')
p.add_argument('--initial',type=Path,required=True)
p.add_argument('--known',type=Path,nargs='+',required=True)
p.add_argument('--original',type=Path,nargs=2,required=True)
p.add_argument('--previous-frontier',type=Path,required=True)
p.add_argument('--scan',nargs=3,action='append',default=[])
a=p.parse_args();here=Path(__file__).resolve().parent
paths=list(a.known); scans=list(a.scan);seed=a.initial;a.work.mkdir(parents=True,exist_ok=True)
def call(name,*args):
    subprocess.run([sys.executable,str(here/name),*map(str,args)],check=True)
for i in range(a.limit):
    cases=json.loads(Path(str(seed)+'.charts.json').read_text()); fresh=json.loads(Path(str(seed)+'.seeds.json').read_text())
    assert len(cases)==len(fresh)
    if not fresh:break
    prefix=a.work/f'generation-{i+1:03d}'
    inp=Path(str(prefix)+'-four'); raw=Path(str(inp)+'.raw')
    call('asymmetric_four_chart_input.py',str(seed)+'.charts.json','--out',inp)
    start=time.monotonic()
    with Path(str(inp)+'.in').open('rb') as fin,raw.open('wb') as fout:
        subprocess.run([a.native.resolve(),'1',str(a.q)],stdin=fin,stdout=fout,check=True)
    Path(str(inp)+'.time').write_text(str(time.monotonic()-start))
    scans.append([str(seed)+'.charts.json',str(inp)+'.json',raw])
    paths.append(str(seed)+'.seeds.json')
    args=['--known',*paths,'--old-seeds',*a.original,'--old-frontier',a.previous_frontier]
    for triple in scans:args+=['--scan',*triple]
    call('asymmetric_four_merge.py',*args,'--out',prefix)
    rec=json.loads(Path(str(prefix)+'.receipt.json').read_text())
    if rec['witnesses']:
        print('FIVE',json.dumps(rec['witnesses']),flush=True);break
    print('depth',i+1,'fresh',rec['additional_shapes'],'total',rec['reference_classes']+rec['additional_shapes'],flush=True)
    seed=prefix
