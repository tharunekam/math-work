"""Kernel-evaluate the real branch conflict computations in a bit routing circuit."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import time
from routing import Circuit, branches, read_cnf

p=argparse.ArgumentParser(description=__doc__)
for key in ('cnf','tree','lean','work','receipt'):p.add_argument(key,type=Path)
a=p.parse_args();work=a.work.resolve();work.mkdir(parents=True,exist_ok=True)
here=Path(__file__).resolve().parent
shutil.copyfile(here/'BitRoute.lean',work/'BitRoute.lean')
circ=Circuit(read_cnf(a.cnf));cert=list(map(int,a.tree.read_text().split()))
paths=list(branches(cert));steps=max(circ.refute(path) for path in paths)
def stages(xs):return '['+','.join(f'({d},{m:#x})' for d,m in xs)+']'
src=['import BitRoute','','namespace W40RouteCase','open W40BitRoute',
    'def network : List Stage := '+stages(circ.sw),'def copies : List Stage := '+stages(circ.spread),
    'def k : Circuit := ⟨network,network.reverse,copies,',
    f'  {circ.negative:#x},{circ.padding:#x},{circ.starts:#x}⟩',
    'def trials : List Nat := ['+','.join(hex(circ.seed(path)) for path in paths)+']',
    'set_option maxRecDepth 65536 in','set_option maxHeartbeats 20000000 in',
    f'theorem all_conflicts : trials.all (check k {steps}) = true := by decide +kernel',
    'end W40RouteCase','#print axioms W40RouteCase.all_conflicts','']
(work/'RouteCase.lean').write_text('\n'.join(src))
rlist=[];env=dict(os.environ,LEAN_PATH=str(work)+':'+os.environ.get('LEAN_PATH',''))
sha=lambda p:sha256(p.read_bytes()).hexdigest()
for name in ('BitRoute','RouteCase'):
    cmd=[str(a.lean.resolve()),'-j1','-DElab.async=false','-s','131072','-o',name+'.olean',name+'.lean']
    start=time.monotonic()
    res=subprocess.run(cmd,cwd=work,env=env,capture_output=True,text=True)
    rlist.append(dict(module=name,command=cmd,exit=res.returncode,seconds=round(time.monotonic()-start,3),stdout=res.stdout,
        stderr=res.stderr,source_sha256=sha(work/(name+'.lean')),source_bytes=(work/(name+'.lean')).stat().st_size,
        olean_sha256=sha(work/(name+'.olean')) if res.returncode==0 else None))
    if res.returncode or 'warning:' in res.stdout:break
record=dict(scope='Exact closed Boolean conflict tests on all encoded terminal assignments. Geometry-to-network soundness requires a separate theorem.',
    lean=subprocess.check_output([a.lean,'--version'],text=True).strip(),cnf_sha256=sha(a.cnf),tree_sha256=sha(a.tree),terminals=len(paths),round_limit=steps,modules=rlist)
a.receipt.write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(rlist))
if len(rlist)!=2 or any(x['exit'] for x in rlist):raise SystemExit(1)
