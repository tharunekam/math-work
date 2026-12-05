"""Construct a batched kernel evaluation of actual branch assignments with optional staged reduction."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import time
from routing import Circuit,read_cnf,branches
p=argparse.ArgumentParser(description=__doc__)
for key in ('cnf','tree','lean','work','receipt'):p.add_argument(key,type=Path)
p.add_argument('--staged',action='store_true')
a=p.parse_args();a.work.mkdir(parents=True,exist_ok=True);out=a.work.resolve()
here=Path(__file__).resolve().parent
for n in ('BitRoute','BatchRoute'):shutil.copyfile(here/(n+'.lean'),out/(n+'.lean'))
k=Circuit(read_cnf(a.cnf));paths=list(branches(list(map(int,a.tree.read_text().split()))))
n=max(k.refute(path) for path in paths);w=k.width;b=len(paths)
# Each sector's facts only increase. At round n the last sector already has a conflict.
source=['import BatchRoute','','namespace W40MultiRow','open W40BitRoute']
def stages(xs):return '['+','.join(f'({d},{m:#x})' for d,m in xs)+']'
source+=['def net : List Stage := '+stages(k.sw),'def cp : List Stage := '+stages(k.spread),
         f'def base : Circuit := ⟨net,net.reverse,cp,{k.negative:#x},{k.padding:#x},{k.starts:#x}⟩',
         f'def factor : Nat := ((2:Nat)^({w}*{b})-1) / (2^{w}-1)',
         'def k := repeatCircuit factor base','def seed : Nat := '+' + '.join(f'({k.seed(path):#x} <<< {w*i})' for i,path in enumerate(paths))]
source+=['set_option maxRecDepth 65536 in','set_option maxHeartbeats 20000000 in',f'theorem checked : run k {w} {b} {n-1} seed = true := by']
if a.staged:source+=[f'  iterate {n-1}','    apply move','    · conv => lhs; reduce']
source+=['  decide +kernel','end W40MultiRow','#print axioms W40MultiRow.checked','']
(out/'MultiRow.lean').write_text('\n'.join(source))
sha=lambda p:sha256(p.read_bytes()).hexdigest()
env=dict(os.environ,LEAN_PATH=str(out)+':'+os.environ.get('LEAN_PATH',''));info=[]
for name in ('BitRoute','BatchRoute','MultiRow'):
    cmd=[str(a.lean.resolve()),'-j1','-DElab.async=false','-s','131072','-o',name+'.olean',name+'.lean']
    start=time.monotonic();r=subprocess.run(cmd,cwd=out,env=env,capture_output=True,text=True)
    info.append(dict(module=name,command=cmd,exit=r.returncode,seconds=round(time.monotonic()-start,3),stdout=r.stdout,stderr=r.stderr,
        source_sha256=sha(out/(name+'.lean')),source_bytes=(out/(name+'.lean')).stat().st_size,
        olean_sha256=sha(out/(name+'.olean')) if r.returncode==0 else None))
    if r.returncode or 'warning:' in r.stdout:break
rec=dict(scope='Kernel certifies the actual simultaneous arithmetic conflicts on these encoded terminal assignments; the geometric routing proof is separate.',
         toolchain=subprocess.check_output([a.lean,'--version'],text=True).strip(),cnf_sha256=sha(a.cnf),tree_sha256=sha(a.tree),
         rows=b,steps=n-1,sector_bits=w,staged=a.staged,checks=info)
a.receipt.write_text(json.dumps(rec,indent=2)+'\n');print([(r['module'],r['exit'],r['seconds'],r['stdout'][:300]) for r in info])
if len(info)!=3 or any(i['exit'] for i in info):raise SystemExit(1)
