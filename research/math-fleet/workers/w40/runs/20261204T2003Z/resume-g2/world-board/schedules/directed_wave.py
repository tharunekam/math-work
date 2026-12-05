"""Normalize a full 256-rank directed wave page at a time on the 17,329-world seed."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

p=argparse.ArgumentParser(description=__doc__)
for key in ["lean","work","seed"]:p.add_argument(key,type=Path)
p.add_argument("--limit",type=int,default=35)
p.add_argument("--length",type=int,default=128)
p.add_argument("--engine",choices=["fast","generic"],default="fast")
p.add_argument("--seed-import",default="ActualBoard")
p.add_argument("--seed-expression",default="W40SeedBenchmark.board")
a=p.parse_args();a.work.mkdir(parents=True,exist_ok=True)
lean=a.lean.resolve();out=a.work.resolve();seed=a.seed.resolve()
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
prefix="DirectedWave"+("Fast" if a.engine=="fast" else "Raw")
root=(out/(prefix+"Base.lean"))
root.write_text('import '+('FastDirected' if a.engine=='fast' else 'DirectedBlocks')+'\nimport '+a.seed_import+'\n')
libs=os.environ.get('LEAN_PATH','')
env=os.environ.copy();env['LEAN_PATH']=str(out)+':'+str(seed)+':'+libs
def check(name):
    src=out/(name+'.lean');record=out/(name+'.json');obj=out/(name+'.olean')
    if record.exists() and obj.exists():
        r=json.loads(record.read_bytes())
        if r['exit']==0 and r['source_sha256']==h(src) and r['olean_sha256']==h(obj):return r
    cmd=[str(lean),'-j1','-DElab.async=false','-s','131072','-o',obj.name,src.name]
    start=time.monotonic();proc=subprocess.run(cmd,cwd=out,env=env,capture_output=True,text=True)
    r=dict(command=cmd,lean_version=subprocess.check_output([str(lean),'--version'],text=True).strip(),seconds=round(time.monotonic()-start,3),exit=proc.returncode,stdout=proc.stdout,stderr=proc.stderr,source_sha256=h(src),olean_sha256=h(obj) if obj.exists() else None,olean_bytes=obj.stat().st_size if obj.exists() else None)
    record.write_text(json.dumps(r,indent=2)+'\n')
    print(name,r['seconds'],r['exit'],flush=True)
    if r['exit'] or r['stderr'] or 'warning:' in r['stdout'] or 'sorryAx' in r['stdout'] or 'error:' in r['stdout']:raise SystemExit(r['stdout'][-500:]+r['stderr'][-500:] or 1)
    return r
prev=prefix+'Base';check(prev);reports=[]
mask='((1 <<< 17329) - 1)'
for page in range(a.limit):
    name=prefix+str(page)
    text=f'import {prev}\nnamespace {name}\nopen W40PackedBoard W40DirectedWorlds\n'
    b=a.seed_expression if page==0 else prev+'.result'
    for part in range((256+a.length-1)//a.length):
        rows=f'(((directedBlock 0 {page}).drop {a.length*part}).take {a.length})'
        step=f'W40DirectedFast.applyFast {mask} {b} {rows}' if a.engine=='fast' else f'applyRows W40Joint.read {mask} {rows} {b}'
        text+=f'set_option maxRecDepth 131072 in\nset_option maxHeartbeats 100000000 in\ndef p{part} : {{b : Board // {step} = b}} := by\n  refine ⟨?value, ?equal⟩\n  case equal => conv => lhs; reduce\n'
        b='p'+str(part)+'.val'
    text+=f'def result : Board := {b}\nend {name}\n#print axioms {name}.result\n'
    (out/(name+'.lean')).write_text(text)
    r=check(name);reports.append(r)
    (out/'progress.json').write_text(json.dumps(dict(completed_pages=len(reports),wave=0,worlds=17329,source_seed=a.seed_expression,engine=a.engine,seconds=sum(r['seconds'] for r in reports)),indent=2)+'\n')
    prev=name
