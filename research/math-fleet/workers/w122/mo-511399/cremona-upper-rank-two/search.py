"""Run the eight-chart exact rational-origin calculation on each named source, with resumable shards."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
import json
from pathlib import Path
import sys

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here/'deps'))
from reverse_points import run_model
from all_origins import check as single

def process(job):
    shard,radius,need=job
    path=here/f"r{radius}-n{need}-{shard.name}"
    if path.exists():return
    temp=path.with_suffix('.tmp')
    with gzip.open(shard,'rt') as inputs,gzip.open(temp,'wt') as outputs:
        for line in inputs:
            model=json.loads(line)
            result=single((model,radius)) if need==1 else run_model((model,radius,need))
            outputs.write(json.dumps(result,separators=(',',':'))+'\n')
            for slopes,marks in result['models']:
                if len(marks)>=6:print('SIX',result['id'],slopes,marks,flush=True)
    temp.replace(path)
    print('done',shard.name,flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('radius',type=int)
    ap.add_argument('need',type=int)
    ap.add_argument('--workers',type=int,default=2)
    opt=ap.parse_args()
    src=sorted(here.glob('allgens.*.jsonl.gz'))
    with ProcessPoolExecutor(max_workers=opt.workers) as pool:
        list(pool.map(process,[(p,opt.radius,opt.need) for p in src]))
