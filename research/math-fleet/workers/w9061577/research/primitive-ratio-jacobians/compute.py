"""Archive exact PARI descent output. The bounds are retained separately from listed points."""
import concurrent.futures
import json
import math
import os
import re
import subprocess
from pathlib import Path
def run(uv):
    u,v = uv
    p = subprocess.run(["timeout","120","gp","-fq","descent.gp"],env=dict(os.environ,W77U=str(u),W77V=str(v)),capture_output=True,text=True)
    lines = [l for l in p.stdout.splitlines() if l.startswith("[")]
    if p.returncode!=0 or len(lines)!=1 or "***   at " in p.stderr:
        return dict(u=u,v=v,exit=p.returncode,diagnostics=p.stderr[-1000:])
    return dict(u=u,v=v,exit=0,pari=lines[0])
uvs = [(u,v) for v in range(3,32,2) for u in range(1,v+1,2) if math.gcd(u,v)==1]
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    for row in pool.map(run,uvs):
        print(json.dumps(row),flush=True)
