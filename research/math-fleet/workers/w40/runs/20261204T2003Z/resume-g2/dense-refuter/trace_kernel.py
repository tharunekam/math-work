"""Verify independently generated unit-propagation states at every fork in a reflected cell."""
from pathlib import Path
import argparse,json,os,subprocess,time,hashlib
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('cell',type=int);p.add_argument('work',type=Path);p.add_argument('trace',type=Path)
p.add_argument('lean',type=Path);p.add_argument('receipt',type=Path)
a=p.parse_args();folder=a.work.resolve()
def state(word):
    raw,pending=word.split(':')
    return f'(⟨{int(raw):#x},[{pending}]⟩ : State)'
prefix=f'Trace{a.cell}'
graph=prefix+'Graph'
def write(module,src):(folder/(module+'.lean')).write_text(src+'\n')
head='namespace W40TraceCertificate\nopen W40RankedPool W40MaskSolver W40DenseTree W40BranchSteps\n'
opts='set_option maxRecDepth 100000\nset_option maxHeartbeats 50000000\n'
write(graph,f'import Ranked{a.cell}Root\nimport BranchSteps\n'+head+opts+'''
deriving instance DecidableEq for State
def circuit : {rs : Rows // build gathered.val = rs} := by
  refine ⟨?tree,?proof⟩
  case proof => conv => lhs; reduce
def rs := circuit.val
end W40TraceCertificate''')
lines=a.trace.read_text().splitlines();i,seed,start=lines[0].split();assert i=='I'
nodes={};imports=[];checks=[]
for line in lines[1:]:
    kind,k,s,*rest=line.split();nodes[int(k)]=(kind,s,rest)
for n,kk in enumerate(range(0,len(nodes),12)):
    module=f'{prefix}Local{n:03}';imports.append(module)
    src=[f'import {graph}',head,opts]
    for k in list(nodes)[kk:kk+12]:
        kind,s,rest=nodes[k]
        after='none' if kind=='D' else 'some '+state(rest[1])
        src.append(f'theorem step{k} : drain rs 2081 {state(s)} = {after} := by decide +kernel')
    write(module,'\n'.join(src+['end W40TraceCertificate']))
root=prefix+'Complete'
src=[f'import {m}' for m in imports]+[head,opts,
f'theorem boot : query none rs ⟨{int(seed):#x},[]⟩ = some {state(start)} := by decide +kernel']
for k in sorted(nodes,reverse=True):
    kind,s,rest=nodes[k]
    expr=f'dead step{k}' if kind=='D' else f'fork {rest[0]} {state(rest[1])} step{k} refute{2*k} refute{2*k+1}'
    src.append(f'private theorem refute{k} : Dead rs {state(s)} := {expr}')
src+=['open W40GuardedRows W40PairData W40Rules W40Coloring W40Atoms W40Reflection W40PairCheck',
'theorem geometry {h : Coloring} (p : Holds h (cube (left e))) (q : Holds (mirror h) (cube (right e))) : Target h := by',
'  intro pk c1 c2 c3 c4','  apply Classical.byContradiction','  intro no',
'  have sound : Sound (fun n => atomValue h (decode n)) rs := by','    change Sound _ circuit.val','    rw [← circuit.property]','    exact build_sound _ (gathered.property h pk no (fixedUnits_hold c1 c2 c3 c4))',
'  apply start sound _ boot refute1',
f'  have initial : seed (given (cube (left e)) (cube (right e))) = {int(seed):#x} := by decide +kernel',
'  rw [← initial]','  apply seeded','  intro l hl','  rcases List.mem_append.mp hl with hp | hq',
'  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp','    exact p a ha','  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq','    exact q a ha',
'end W40TraceCertificate','#print axioms W40TraceCertificate.geometry'];write(root,'\n'.join(src))
sha=lambda x:hashlib.sha256(x.read_bytes()).hexdigest()
env=dict(os.environ,LEAN_PATH=str(folder)+':'+os.environ['LEAN_PATH'])
for mod in [graph,*imports,root]:
    src=folder/(mod+'.lean');cmd=[str(a.lean.resolve()),'-j1','-DElab.async=false','-s','131072','-o',mod+'.olean',src.name]
    begin=time.monotonic();res=subprocess.run(cmd,cwd=folder,env=env,capture_output=True,text=True)
    ok=res.returncode==0 and not ('warning:' in res.stdout or 'sorryAx' in res.stdout)
    r=dict(module=mod,command=cmd,exit=res.returncode,clean=ok,elapsed_seconds=round(time.monotonic()-begin,3),source_sha256=sha(src),stdout=res.stdout,stderr=res.stderr,olean_sha256=sha(folder/(mod+'.olean')) if ok else None)
    (folder/(mod+'.json')).write_text(json.dumps(r,indent=2)+'\n');checks.append(r)
    if not ok:break
complete=len(checks)==len(imports)+2 and all(c['clean'] for c in checks)
a.receipt.write_text(json.dumps(dict(complete=complete,cell=a.cell,nodes=len(nodes),source_trace_sha256=sha(a.trace),kernel=subprocess.check_output([a.lean,'--version'],text=True).strip(),checks=checks),indent=2)+'\n')
print(checks[-1]['module'],checks[-1]['exit'],checks[-1]['stdout'][:750]);raise SystemExit(0 if complete else 1)
