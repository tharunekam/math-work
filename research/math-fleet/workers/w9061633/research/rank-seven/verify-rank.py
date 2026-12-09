"""Run the actual pinned Lean kernel on factored thirteen-point certificates."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('stage',choices=['geometry','common','shard','join'])
parser.add_argument('work',type=Path)
parser.add_argument('--shard',type=int,default=0)
args=parser.parse_args()
work=args.work.resolve();work.mkdir(exist_ok=True,parents=True)
rec=work/'receipts';rec.mkdir(exist_ok=True)
env={**os.environ,'LEAN_PATH':str(work)}
version=subprocess.check_output(['lean','--version'],text=True)
assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
for name in ['emit-core-layers.py','emit-batches.py']:
    subprocess.run([sys.executable,str(root/name)],check=True)
def build(n):
    source=(root/(n+'.lean'))
    if not source.is_file():source=root/'batches'/(n+'.lean')
    target=work/(n+'.lean');shutil.copyfile(source,target)
    command=['lean','-j1','-DElab.async=false','-DwarningAsError=true','--json','-o',n+'.olean',n+'.lean']
    start=time.monotonic()
    p=subprocess.run(command,cwd=work,env=env,capture_output=True)
    out=p.stdout.decode(errors='replace');err=p.stderr.decode(errors='replace')
    (rec/(n+'.json')).write_text(json.dumps(dict(module=n,command=command,source_sha256=hashlib.sha256(target.read_bytes()).hexdigest(),lean=version,stdout=out,stderr=err,exit=p.returncode,seconds=time.monotonic()-start),indent=2)+'\n')
    if out:print(out,flush=True)
    if err:print(err,file=sys.stderr,flush=True)
    assert p.returncode==0 and not err,n
    messages=[json.loads(line) for line in p.stdout.splitlines()]
    assert all(m['severity']=='information' and 'sorryAx' not in m.get('data','') for m in messages),n
    assert (work/(n+'.olean')).is_file() and (work/(n+'.olean')).stat().st_size>0
    print('KERNEL',n,round(time.monotonic()-start,3),flush=True)
if args.stage=='geometry':
    for n in ['ExactPartition','SevenEnumerate','SevenInput','SevenColumns','SevenPromotion','SevenGeometry','SevenUnique','SevenPrivateSites','SevenSelection']:
        build(n)
elif args.stage=='common':
    for n in ['ExactPartition','SevenEnumerate','SevenCoreStep','SevenOrbitTable','SevenOrbitSound','SevenCoreParts']:
        build(n)
    for n in range(14):build(f'SevenCoreLayer{n:02}')
    build('SevenLiteralCores')
elif args.stage=='shard':
    assert 0<=args.shard<4
    for n in range(args.shard,22,4):build(f'SevenPart{n:02}')
else:
    build('SevenRankClassified')
