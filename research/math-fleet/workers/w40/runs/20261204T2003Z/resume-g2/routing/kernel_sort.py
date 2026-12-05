"""Measure a real kernel refutation using data-derived switch controls and compact branch seeds."""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,subprocess,time,shutil
from routing import Circuit,read_cnf,branches,bitmask
from sort_network import build_sort
p=argparse.ArgumentParser(description=__doc__)
for arg in ('cnf','tree','lean','output','receipt'):p.add_argument(arg,type=Path)
a=p.parse_args();here=Path(__file__).resolve().parent;out=a.output.resolve();out.mkdir(exist_ok=True,parents=True)
c=Circuit(read_cnf(a.cnf));planes,ps,nkeys=build_sort(c)
paths=list(branches(list(map(int,a.tree.read_text().split()))))
rounds=max(c.refute(x) for x in paths)
N=c.n;W=c.width;B=len(paths);full=bitmask(W,range(0,W,2));levels=N.bit_length()-1
src=['import Sorter','','namespace W40SortCase','open W40BitRoute',
    f'def full : Nat := (2^{W}-1)/3',
    'def labels : List Nat := ['+','.join(map(hex,planes))+']',
    f'def prepared := prepare {levels} {len(c.spread)} full {c.negative:#x} {c.padding:#x} {c.starts:#x} labels',
    f'def factor : Nat := ((2:Nat)^({W}*{B})-1)/(2^{W}-1)',
    'def k := repeatCircuit factor prepared.1',
    'def condition : List (List (Nat × Bool)) := ['+','.join('['+','.join(f'({abs(l)},{str(l>0).lower()})' for l in path)+']' for path in paths)+']',
    f'def seed := batchSeeds {W} full prepared.2 condition',
    'set_option maxRecDepth 65536 in','set_option maxHeartbeats 20000000 in',
    f'theorem checked : run k {W} {B} {rounds-1} seed = true := by decide +kernel','end W40SortCase','#print axioms W40SortCase.checked','']
(out/'SortCase.lean').write_text('\n'.join(src))
sha=lambda p:sha256(p.read_bytes()).hexdigest()
env=dict(os.environ,LEAN_PATH=str(out)+':'+os.environ.get('LEAN_PATH',''));rs=[]
for name in ('BitRoute','BatchRoute','Sorter','SortCase'):
    if name!='SortCase':shutil.copyfile(here/(name+'.lean'),out/(name+'.lean'))
    cmd=[str(a.lean.resolve()),'-j1','-DElab.async=false','-s','131072','-o',name+'.olean',name+'.lean']
    start=time.monotonic();r=subprocess.run(cmd,cwd=out,env=env,capture_output=True,text=True)
    rs.append(dict(module=name,command=cmd,exit_code=r.returncode,elapsed_seconds=round(time.monotonic()-start,3),stdout=r.stdout,stderr=r.stderr,
       source_sha256=sha(out/(name+'.lean')),source_bytes=(out/(name+'.lean')).stat().st_size,olean_sha256=sha(out/(name+'.olean')) if not r.returncode else None))
    if r.returncode or 'warning:' in r.stdout:break
rec=dict(scope='Kernel arithmetic refutation for closed geometric core and tree arrays with data-derived routing. General interpretation of the geometry and split tree is a separate proof obligation.',
    version=subprocess.check_output([a.lean,'--version'],text=True).strip(),cnf_sha256=sha(a.cnf),tree_sha256=sha(a.tree),rows=B,clauses=len(c.clauses),
    rounds=rounds,ports=N,sort_stages=len(c.sw),ordinal_bits=nkeys,checks=rs)
a.receipt.write_text(json.dumps(rec,indent=2)+'\n');print([(r['module'],r['exit_code'],r['elapsed_seconds'],r['stdout'][:260]) for r in rs])
if len(rs)!=4 or any(r['exit_code'] for r in rs):raise SystemExit(1)
