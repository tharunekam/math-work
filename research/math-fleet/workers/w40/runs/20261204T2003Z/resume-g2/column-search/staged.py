"""Produce kernel-checked propagation cut points without placing inferred states in the source."""
import argparse,json,os,subprocess,time,hashlib,resource
from pathlib import Path
from columns import plan
p=argparse.ArgumentParser(description=__doc__)
for arg in ['trees','seed_trace','work','lean','receipt']:p.add_argument(arg,type=Path)
p.add_argument('cell',type=int);p.add_argument('--cut',default=4,type=int);a=p.parse_args()
w=a.work.resolve();w.mkdir(exist_ok=True,parents=True)
ts=iter(map(int,a.trees.read_text().splitlines()[a.cell].split()[4:]));t=plan(ts);assert next(ts,None) is None
ex=int(a.seed_trace.read_text().splitlines()[0].split()[1])
head='namespace W40ColStaged\nopen W40ColumnSolver W40MaskSolver W40ColPilot\n'
options='set_option maxRecDepth 100000\nset_option maxHeartbeats 50000000\n'
def write(m,s):(w/(m+'.lean')).write_text(s+'\n')
size=lambda t:0 if t is None else 1+size(t[1])+size(t[2])
def fmt(t):return '.leaf' if t is None else f'(.node {t[0]} {fmt(t[1])} {fmt(t[2])})'
pre=f'StagedCol{a.cell}'
base=pre+'Setup';trees=[];actions=[]
def process(t,k,s):
    if size(t)<=a.cut:
        trees.append(f'def t{k} : Plan := {fmt(t)}')
        actions.append(f'def pass{k} : PLift (search g {s} t{k} = true) := ⟨by decide +kernel⟩')
        return
    i,y,n=t
    # Normalization instantiates the metavariable with the actual checked successor.
    actions.append(f'def next{k} : {{v : State // propagate g 2081 {s} = some v}} := by\n  refine ⟨?v,?check⟩\n  case check => conv => lhs; reduce')
    process(y,2*k,f'(add g next{k}.val (flip {i}))')
    process(n,2*k+1,f'(add g next{k}.val {i})')
    trees.append(f'def t{k} : Plan := .node {i} t{2*k} t{2*k+1}')
    actions.append(f'def pass{k} : PLift (search g {s} t{k} = true) := ⟨node_ok next{k}.property pass{2*k}.down pass{2*k+1}.down⟩')
process(t,1,'initialState')
write(base,f'import Col{a.cell}Base\nimport LocalSteps\n'+head+options+
    f'def ex := {ex:#x}\ntheorem seedEq : original = ex := by decide +kernel\ndef initialState := initial g ex clues\n'+'\n'.join(trees)+'\nend W40ColStaged')
modules=[base]
for j in range(0,len(actions),6):
    m=pre+f'Block{j//6:03}'
    write(m,'import '+modules[-1]+'\n'+head+options+'\n'.join(actions[j:j+6])+'\nend W40ColStaged')
    modules.append(m)
final=pre+'Conclusion'
write(final,'import '+modules[-1]+'\n'+head+'''open W40RankedPool W40GuardedRows W40PairData W40Reflection W40Coloring W40Rules W40Atoms
theorem geometry {h : Coloring} (p : Holds h (cube (left e))) (q : Holds (mirror h) (cube (right e))) : Target h := by
  intro pk c1 c2 c3 c4
  apply Classical.byContradiction
  intro no
  apply W40ColumnSolver.impossible (v := fun i => atomValue h (decode i)) g _ _ _ _ pass1.down
  · intro j
    apply W40OrdinalTable.get_valid (P := W40MaskSolver.Models (fun n => atomValue h (decode n))) table.val _ j
    rw [← table.property]
    exact W40OrdinalTable.build_valid (taut _) _ (gathered.property h pk no (fixedUnits_hold c1 c2 c3 c4))
  · change W40MaskSolver.Good _ (initial g ex clues).excluded
    rw [start_good,← seedEq]
    apply seeded
    intro l hl
    rcases List.mem_append.mp hl with hp | hq
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
      exact p a ha
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
      exact q a ha
end W40ColStaged
#print axioms W40ColStaged.geometry''')
modules.append(final);checks=[];sha=lambda x:hashlib.sha256(x.read_bytes()).hexdigest()
for mod in modules:
    src=w/(mod+'.lean');env=dict(os.environ,LEAN_PATH=str(w)+':'+os.environ['LEAN_PATH'])
    cmd=[str(a.lean.resolve()),'-j1','-DElab.async=false','-s','131072','-o',mod+'.olean',src.name]
    when=time.monotonic();r=subprocess.run(cmd,cwd=w,env=env,capture_output=True,text=True)
    ok=not r.returncode and 'warning:' not in r.stdout and 'sorryAx' not in r.stdout
    row=dict(module=mod,command=cmd,exit=r.returncode,seconds=round(time.monotonic()-when,3),clean=ok,stdout=r.stdout,stderr=r.stderr,source_sha256=sha(src),olean_sha256=sha(w/(mod+'.olean')) if ok else None)
    checks.append(row);(w/(mod+'.json')).write_text(json.dumps(row,indent=2)+'\n')
    if not ok:break
done=len(modules)==len(checks) and all(q['clean'] for q in checks)
a.receipt.write_text(json.dumps(dict(complete=done,case=a.cell,tree_decisions=size(t),groups=len(modules)-2,scope='Exact reflected geometric outcome, with each intermediate state synthesized and checked by Lean.',checks=checks),indent=2)+'\n')
print(checks[-1]['module'],checks[-1]['exit'],checks[-1]['stdout'][:1000]);raise SystemExit(0 if done else 1)
