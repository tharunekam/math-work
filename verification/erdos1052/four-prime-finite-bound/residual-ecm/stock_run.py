"""Run one sequential reproducible GMP-ECM curve for each listed sigma and input."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import resource
import subprocess
import time
base=Path(__file__).resolve().parent
para=argparse.ArgumentParser()
para.add_argument('B1',type=int);para.add_argument('B2',type=int);para.add_argument('first',type=int);para.add_argument('last',type=int)
a=para.parse_args()
program=base/'scratch-stock/usr/bin/ecm'
env={**os.environ,'LD_LIBRARY_PATH':str(base/'scratch-stock/usr/lib/x86_64-linux-gnu'),'OMP_NUM_THREADS':'1'}
logs=base/'stock-logs';logs.mkdir(exist_ok=True)
out=base/f'stock-{a.B1}-{a.first}-{a.last}.jsonl'
start=time.perf_counter()
with out.open('x') as f:
    for sigma in range(a.first,a.last+1):
        for p in (2657,3761):
            for sign in (-1,1):
                w=2**p+sign*2**((p+1)//2)+1
                den=5 if w%5==0 else 1; n=w//den
                t=time.perf_counter()
                cmd=[str(program),'-one','-sigma',str(sigma),'-maxmem','16',str(a.B1),str(a.B2)]
                r=subprocess.run(cmd,input=str(n)+'\n',capture_output=True,text=True,env=env)
                raw=r.stdout+r.stderr
                log=logs/f'{a.B1}-{a.B2}-{sigma}-{p}-{sign}.log'
                log.write_text(raw)
                match=re.search(r'Factor found in step (\d+): (\d+)',raw)
                factor=int(match[2]) if match else None
                if r.returncode==0:
                    assert not match and ('Step 2 took' in raw)
                else:
                    assert match and n%factor==0
                proper=factor if factor is not None and 1<factor<n else None
                row=dict(p=p,sign=sign,divide=den,sigma=sigma,B1=a.B1,B2=a.B2,returncode=r.returncode,
                         factored_at=int(match[1]) if match else None,reported_factor=factor,proper_factor=proper,
                         F_mod_3=proper%3 if proper else None,cofactor_mod_3=(n//proper)%3 if proper else None,
                         support_gcd=math.gcd(proper,2*5*23*41*53*97) if proper else None,
                         elapsed_seconds=round(time.perf_counter()-t,3),log=str(log.relative_to(base)))
                print(json.dumps(row),file=f,flush=True)
                if proper:
                    print('Proper factor',row,flush=True)
                    break
            else:continue
            break
        else:continue
        break
res=resource.getrusage(resource.RUSAGE_CHILDREN)
out.with_suffix('.resource.json').write_text(json.dumps(dict(total_seconds=time.perf_counter()-start,user_cpu=res.ru_utime,
    sys_cpu=res.ru_stime,peak_rss_kib=res.ru_maxrss,executable_sha256=hashlib.sha256(program.read_bytes()).hexdigest()),indent=2)+'\n')
