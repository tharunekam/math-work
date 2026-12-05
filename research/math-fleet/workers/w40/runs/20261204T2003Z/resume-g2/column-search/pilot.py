"""Emit the clause-position hint table for one audited geometric pool and test its closed target."""
from pathlib import Path
from hashlib import sha256
import json,os,argparse,subprocess,time
from columns import literal
a=argparse.ArgumentParser(description=__doc__)
for x in ('cnf','groups','assumptions','output','lean','receipt'):a.add_argument(x,type=Path)
a.add_argument('case',type=int);a.add_argument('--base-only',action='store_true');q=a.parse_args();i=q.case;w=q.output.resolve();w.mkdir(exist_ok=True,parents=True)
cs=[[literal(int(a)) for a in line.split()[:-1]] for line in q.cnf.read_text().splitlines() if line and line[0] not in 'cp']
ids=list(map(int,q.groups.read_text().splitlines()[i].split()));fs=[cs[j] for j in ids]
occ=[0]*2080;pad=0;active=0
for j,r in enumerate(fs):
    active|=1<<(4*j)
    for k in range(4):
        if k<len(r):occ[r[k]]|=1<<(4*j+k)
        else:pad|=1<<(4*j+k)
ass=[literal(-int(v)) for v in q.assumptions.read_text().splitlines()[i].split()[2:]]
pre=f'Col{i}'
def write(k,t):(w/(k+'.lean')).write_text(t)
parts=[]
for base in range(0,len(occ),256):
    mod=pre+'Hints'+str(base);parts.append(mod)
    def tree(a,b):
        if b-a==1:return f'(.value {occ[a]:#x})'
        m=(a+b)//2
        return f'(.split {m} {tree(a,m)} {tree(m,b)})'
    write(mod,'import OrdinalTable\nnamespace W40ColPilot\ndef hints'+str(base)+' : W40OrdinalTable.Table := '+tree(base,min(base+256,len(occ)))+'\nend W40ColPilot\n')
head='namespace W40ColPilot\nopen W40ColumnSolver W40GuardedRows W40RankedPool W40PairData W40Rules W40Reflection W40Coloring W40Atoms\n'
base=pre+'Base';closed=pre+'Closed'
write(base,f'import Ranked{i}Root\nimport ColumnSolver\n'+''.join('import '+m+'\n' for m in parts)+head+
'''set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def table : {xs : W40OrdinalTable.Table // W40OrdinalTable.build gathered.val = xs} := by
  refine ⟨?xs,?proof⟩
  case proof => conv => lhs; reduce
'''+('def occ (i : Nat) : Nat := match i / 256 with\n' + ''.join(f'  | {b//256} => W40OrdinalTable.get i hints{b}\n' for b in range(0,len(occ),256))+'  | _ => 0\n')+f'def g : Index := ⟨(fun j => W40OrdinalTable.get j table.val),occ,{active:#x},{pad:#x}⟩\n'+
'''def original := seed (given (cube (left e)) (cube (right e)))
'''+f'def clues : List Nat := [{",".join(map(str,ass))}]\n'+
'''def test := match proof? with
  | some (t,1) => search g (initial g original clues) (plan t)
  | _ => false
theorem toTarget (pass : test = true) {h : Coloring}
    (p : Holds h (cube (left e))) (q : Holds (mirror h) (cube (right e))) : Target h := by
  intro pk c1 c2 c3 c4
  apply Classical.byContradiction
  intro no
  unfold test at pass
  split at pass
  next t _ =>
    apply W40ColumnSolver.impossible (v := fun n => atomValue h (decode n)) g _ _ _ _ pass
    · intro j
      apply W40OrdinalTable.get_valid (P := W40MaskSolver.Models (fun n => atomValue h (decode n))) table.val _ j
      rw [← table.property]
      exact W40OrdinalTable.build_valid (taut _) _ (gathered.property h pk no (fixedUnits_hold c1 c2 c3 c4))
    · rw [start_good]
      apply seeded
      intro l hl
      rcases List.mem_append.mp hl with hp | hq
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
        exact p a ha
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
        exact q a ha
  next => contradiction
end W40ColPilot
#print axioms W40ColPilot.toTarget
''')
write(closed,'import '+base+'\n'+head+'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 50000000 in\ntheorem pass : test = true := by decide +kernel\ntheorem geometry {h : Coloring} (p : Holds h (cube (left e))) (q : Holds (mirror h) (cube (right e))) : Target h := toTarget pass p q\nend W40ColPilot\n#print axioms W40ColPilot.geometry\n')
modules=[*parts,base]+([] if q.base_only else [closed]);checks=[]
sha=lambda x:sha256(x.read_bytes()).hexdigest()
for mod in modules:
    src=w/(mod+'.lean');env=dict(os.environ,LEAN_PATH=str(w)+':'+os.environ['LEAN_PATH'])
    cmd=[str(q.lean.resolve()),'-j1','-DElab.async=false','-s','131072','-o',mod+'.olean',src.name]
    start=time.monotonic();r=subprocess.run(cmd,cwd=w,env=env,capture_output=True,text=True)
    ok=r.returncode==0 and 'warning:' not in r.stdout and 'sorryAx' not in r.stdout
    rec=dict(module=mod,command=cmd,exit=r.returncode,clean=ok,seconds=round(time.monotonic()-start,3),stdout=r.stdout,stderr=r.stderr,source_sha256=sha(src),olean_sha256=sha(w/(mod+'.olean')) if ok else None)
    checks.append(rec);(w/(mod+'.json')).write_text(json.dumps(rec,indent=2)+'\n')
    if not ok:break
done=len(checks)==len(modules) and all(c['clean'] for c in checks)
q.receipt.write_text(json.dumps(dict(complete=done,scope='index and geometric soundness' if q.base_only else 'closed geometric cell',cell=i,rows=len(fs),toolchain=subprocess.check_output([q.lean,'--version'],text=True).strip(),checks=checks),indent=2)+'\n')
print(checks[-1]['module'],checks[-1]['exit'],checks[-1]['stdout'][:800]);raise SystemExit(0 if done else 1)
