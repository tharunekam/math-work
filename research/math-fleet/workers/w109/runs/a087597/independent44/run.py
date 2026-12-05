"""Independently enumerate eight adjacent billion-index ranges with the W109 five-digit code."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import time
root=Path(__file__).resolve().parent
def check(j):
 lo=36_000_000_001+j*1_000_000_000
 hi=lo+1_000_000_000
 target=root/f"independent-{j}.txt"
 command=[str(root/'enumerate44b'),str(lo),str(hi)]
 started=time.monotonic()
 with target.open('wb') as out:
  done=subprocess.run(command,stdout=out,check=True)
 raw=target.read_bytes()
 row=dict(first=lo,last=hi-1,exit=done.returncode,count=len(raw.splitlines()),sha256=sha256(raw).hexdigest())
 print(j,round(time.monotonic()-started),row,flush=True)
 return row
with ThreadPoolExecutor(max_workers=4) as pool:
 shards=list(pool.map(check,range(8)))
(root/'independent-shards.json').write_text(json.dumps(shards,indent=2)+'\n')
