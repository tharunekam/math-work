"""Generate every 14-colour size-219 skeleton via a maximum 13-point deletion."""
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
ROOT=Path(__file__).resolve().parent
from read_inputs import inputs
def work(item):
    start,words=item
    with tempfile.TemporaryDirectory() as d:
        f=Path(d)/'parents';o=Path(d)/'children'
        f.write_text(''.join(w+'\n' for w in words))
        run=subprocess.run([str(ROOT/'enumerate'),'13','219',str(2**64-1),str(f),'-',str(o)],check=True,capture_output=True,text=True)
        labels=o.read_bytes()
        count=labels.count(b'\n')
        m=re.fullmatch(r'n=14 target=219 parents=(\d+) nodes=(\d+) pruned=(\d+) links=(\d+) complete=1\n',run.stdout)
        assert m and int(m[1])==len(words) and count==int(m[4]) and len(labels)==365*count
        target=ROOT/'ord219'/f'{start:05}.txt.gz'
        target.write_bytes(gzip.compress(labels,compresslevel=1,mtime=0))
        return dict(start=start,count=len(words),nodes=int(m[2]),links=count,raw_sha256=hashlib.sha256(labels).hexdigest())
if __name__=='__main__':
    words=inputs()
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS','3'))) as exe:
        for r in exe.map(work,[(i,words[i:i+40]) for i in range(0,len(words),40)]):
            print(json.dumps(r,separators=(',',':')),flush=True)
