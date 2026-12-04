#!/usr/bin/env python3
"""Run only the assigned three divisor searches and verify each witness in Python."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
import time

ROOT = Path(__file__).resolve().parent
QS = [9473, 9497, 9833]

def search(q, first, stop):
    started = time.monotonic()
    command = [str(ROOT/'search'),str(q),str(first),str(stop)]
    prefix = ROOT/f'q{q}-t{first}-{stop}'
    with prefix.with_suffix('.stdout.log').open('wb') as out, prefix.with_suffix('.stderr.log').open('wb') as err:
        result = subprocess.run(command,stdout=out,stderr=err)
    data = json.loads(prefix.with_suffix('.stdout.log').read_text())
    data.update(command=command,exit_code=result.returncode,elapsed_seconds=round(time.monotonic()-started,3),
                recorded_at=datetime.now(timezone.utc).isoformat(),source_sha256=hashlib.sha256((ROOT/'search.c').read_bytes()).hexdigest())
    if result.returncode == 0:
        r = data['r']
        checks = {'r_eq_4qt_add_1':r == 4*q*data['t']+1,
                  'pow_mod_eq_neg_one':pow(2,2*q,r)==r-1,
                  'r_mod_3_eq_2':r%3==2,'r_mod_5_ne_0':r%5!=0}
        assert all(checks.values()), checks
        data.update(checks=checks,primality_claimed=False,verified=True)
        (ROOT/f'witness-{q}.json').write_text(json.dumps(data,indent=2)+'\n')
    else:
        assert result.returncode == 2 and data.get('not_found') is True
    prefix.with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n')
    return data

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--first',type=int,default=1)
    parser.add_argument('--stop',type=int,default=1000000000)
    args=parser.parse_args()
    with ThreadPoolExecutor(max_workers=3) as pool:
        jobs=[pool.submit(search,q,args.first,args.stop) for q in QS]
        for done in as_completed(jobs):
            print(json.dumps(done.result(),sort_keys=True),flush=True)
