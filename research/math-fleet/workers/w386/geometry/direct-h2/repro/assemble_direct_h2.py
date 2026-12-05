"""Assemble the registered direct H2 proof using the bit-parallel hint proposer and the existing sound RUP checker."""
from pathlib import Path
from hashlib import sha256
import json,re,subprocess
from h2_yes5 import Q
from render_endpoints import N,PARENT,PRE
from central_search import formula,SPLIT
import compact_ground,compact_checks,assemble_flat
from render import checks
k=Q/'kernel';q=Q/'mask-geom-tables';g=N/'H3-c48-ground';geo=q/'geometry';geo.mkdir(exist_ok=True)
u,_,_,_=formula(SPLIT,2);old=(g/'GroundBase.lean').read_text();units='['+','.join('((%d,%d,%d),%s)'%(a,b,c,str(s).lower()) for a,b,c,s in u)+']';old=re.sub(r'def units : List W40Rules.Unit := \[[^\n]*','def units : List W40Rules.Unit := '+units,old)
partname='Direct';work=q/(partname+'-ground');work.mkdir(exist_ok=True);(work/'GroundBase.lean').write_text(old);(q/(partname+'-source-audit.json')).write_text(json.dumps({'geometric_rows':6910}));compact_ground.HERE=q;compact_ground.materialize(partname)
t=(k/'H2Oracle.lean').read_text();t=t[:t.index('def good (i : Nat)')]+'''def hints (j : Nat) := reasons (j-6910)
def good (j : Nat) := W386Ordered.run db j 1 (hints j) (db j)
'''
base=(Q.parent/'h2-endpoints/engine/H2-FT-kernel/FlatBase.lean').read_text();t+=base[base.index('def Slice'):base.index('end W386Flat')]+'end H2Oracle\n'
numeric=q/'checked';numeric.mkdir(exist_ok=True);n=6910;nrows=10529;last=n+nrows-1
(numeric/'manifest.json').write_text(json.dumps({'base':n,'last':last}));blocks,tr=checks(list(range(n,last+1)),16,lambda a,k:f'def p{a} := cert {a} {k}','merge');(numeric/'FlatAll.lean').write_text('namespace H2Oracle\n'+blocks+f"""theorem checked (j : Nat) (lo : {n} ≤ j) (hi : j ≤ {last}) : good j = true :=
  {tr}.down j lo (by omega)
theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (W386Sweep.opp l))
    (h : ∀ j, j < {n} → W386Sweep.Holds p (db j)) : False :=
  W386Ordered.replay hop db hints 1 {n} {last} h checked (by decide +kernel)
end W386Flat
""")
sol=compact_checks.compact(numeric).replace('W386Flat','H2Oracle')
full=(N/'FiniteRules.lean').read_text();sl=assemble_flat.sl;clean=assemble_flat.clean
parts=[full[:full.index('namespace W93Rup')],'namespace W93Rup\n'+sl(full,'def Compatible','theorem compatible_seed')+'end W93Rup'];bits=(Q.parent/'BitResolution.lean').read_text();parts.append(bits[:bits.index('theorem sat_top')]+'end W386Resolution');parts.extend([(N/'PhysicalAtoms.lean').read_text(),(N/'GeometrySound.lean').read_text(),(k/'H2Geom.lean').read_text(),(work/'GroundCompact.lean').read_text()]);pools=(N/'PoolRules.lean').read_text();parts.extend([pools[:pools.index('def pass :')]+'end W386Sweep',(N/'OrderedPool.lean').read_text(),(g/'SweepBridge.lean').read_text(),(k/'H2OracleData.lean').read_text(),t,sol])
bridge=(N.parent/'RegisteredBridge.lean').read_text();parts.append(sl(bridge,'namespace W386Bridge','theorem forParent').replace('private theorem resultOfOutcome','theorem resultOfOutcome')+'end W386Bridge');parts.append('theorem OMA.solution : '+PRE+'.H2 := by\n'+'''  intro g
  dsimp only
  intro hp no5 _ no6 ends flank
  apply W386Bridge.resultOfOutcome hp no5 no6
  apply Classical.byContradiction
  intro hn
  obtain ⟨a,b⟩ := ends
  obtain ⟨c,d,e,f⟩ := flank
  have units : W40Rules.UnitsHold g W386Ground.units := by
    intro u hu
    simp only [W386Ground.units,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  let v : Nat → Prop := fun j => W386Physical.primitive g j = true
  apply H2Oracle.unsat (W386SweepBridge.lit v) (W386SweepBridge.opposite v)
  intro j hj
  simpa only [H2Oracle.db,if_pos hj] using
    W386SweepBridge.holds (W386Ground.geometric (v := v) (g := g) (fun _ _ => Iff.rfl) hp hn units j hj)
''')
txt='import OMAReductions.R_'+PARENT.rsplit('.',1)[0].replace('.','_')+'\nimport Mathlib\n\n'+'\n'.join(map(clean,parts));out=Q/'proofs'/(PARENT+'.lean');out.parent.mkdir(exist_ok=True);out.write_text(txt)
ad=Q.parent/'h2-endpoints/admission-flat1';target='proofs/'+out.name;inputs=Q/'canonical-lint';(inputs/'proofs').mkdir(exist_ok=True,parents=True)
import os
for fld in ['tools','data','reductions']:
 (inputs/fld).mkdir(exist_ok=True)
 for p in (ad/fld).iterdir():
  if p.is_file() and not (fld=='reductions' and p.name==PARENT+'.R1.lean') and not (inputs/fld/p.name).exists():os.link(p,inputs/fld/p.name)
p=inputs/target
if p.exists():p.unlink()
os.link(out,p);v=subprocess.run(['python','tools/lint.py',target,'data/catalog.json'],cwd=inputs,capture_output=True,text=True)
r={'registered_parent_blob':SPLIT,'source':str(out),'bytes':out.stat().st_size,'sha256':sha256(out.read_bytes()).hexdigest(),'local_complete_lean':False,'official_lint':json.loads(v.stdout),'lint_exit':v.returncode,'all_10529_numeric_rows_independent':json.loads((q/'checked-oracle.json').read_text())};(Q/'direct-lint.json').write_text(json.dumps(r,indent=2)+'\n');print(r['bytes'],r['sha256'],r['lint_exit'],r['official_lint']['errors'])

