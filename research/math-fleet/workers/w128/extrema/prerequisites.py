"""Stage the exact source closure for the two finite classifications."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

parser=argparse.ArgumentParser()
parser.add_argument('output',type=Path)
parser.add_argument('--lean',type=Path)
parser.add_argument('--workers',type=int,default=2)
parser.add_argument('--plan',action='store_true')
args=parser.parse_args()
worker=Path(__file__).resolve().parents[1]
receipt=json.loads((worker/'smallbank/verified31.json').read_text())
sources={}
for relative,digest in receipt['sha256_by_worker_relative_path'].items():
    file=worker/relative
    assert sha256(file.read_bytes()).hexdigest()==digest,relative
    assert file.stem not in sources
    sources[file.stem]=file
depends={}
for name,file in sources.items():
    imports=set(re.findall(r'^import (\w+)\s*$',file.read_text(),re.M))
    assert not imports-{'Std','Init'}-sources.keys(),(name,imports-sources.keys())
    depends[name]=imports & sources.keys()
dest=args.output.resolve()
if not args.plan:
    assert args.lean
    lean=args.lean.resolve()
    assert '819816b2' in subprocess.check_output([str(lean),'--version'],text=True)
    dest.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ,LEAN_PATH=str(dest))
def build(name):
    if args.plan:
        return
    source=sources[name]
    out=dest/(name+'.olean')
    with (dest/(name+'.log')).open('w') as log:
        subprocess.run([str(lean),'-j1','-M','2500','-o',str(out),source.name],
                       cwd=source.parent,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
    assert out.stat().st_size>255,name
completed=set()
waiting=set(depends)
running={}
with ThreadPoolExecutor(max_workers=args.workers) as thread:
    while waiting or running:
        for name in sorted(waiting):
            if len(running)>=args.workers:break
            if depends[name]<=completed:
                running[thread.submit(build,name)]=name
                waiting.remove(name)
        assert running,waiting
        finished,_=wait(running,return_when=FIRST_COMPLETED)
        for future in finished:
            future.result()
            completed.add(running.pop(future))
print(f'{len(completed)} source hashes and dependencies verified',flush=True)
