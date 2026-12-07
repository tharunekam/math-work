"""Run a bounded exact descent, preserving genuinely unfinished rows and full diagnostics."""
import concurrent.futures
import json
import math
import os
from pathlib import Path
import subprocess
import sys
base=Path(__file__).resolve().parent
band=int(sys.argv[1])
def could_be_integral(b):
    for p in range(2,b+1):
        if b%p==0 and all(p%k for k in range(2,math.isqrt(p)+1)) and not any((x**3-x-210768)%p==0 for x in range(p)):
            return False
    return True
if band==0:
    ratios=[(1,1)]+[(a['u'],a['v']) for a in map(json.loads,(base/'raw.jsonl').read_text().splitlines()) if 'pari' not in a]
else:
    ratios=[(u,band) for u in range(1,band+1,2) if math.gcd(u,band)==1 and could_be_integral(u+band)]
def run(uv):
    u,v=uv
    result=subprocess.run(['nice','-n','12','timeout','600','gp','-fq',str(base/'descent.gp')],env=dict(os.environ,W77U=str(u),W77V=str(v)),text=True,capture_output=True)
    outputs=[x for x in result.stdout.splitlines() if x.startswith('[')]
    d=dict(u=u,v=v,exit=result.returncode)
    if result.returncode==0 and len(outputs)==1 and '***   at ' not in result.stderr:d['pari']=outputs[0]
    else:d['diagnostics']=result.stderr[-1600:]
    return d
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:
    for row in ex.map(run,ratios):
        print(json.dumps(row),flush=True)
