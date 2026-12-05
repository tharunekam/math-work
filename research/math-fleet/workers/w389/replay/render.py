"""Construct the one-file or two-case registered source from a replayed trace."""
from pathlib import Path
import hashlib,json,re,sys
from solve_case import PINS,WORKER,TARGET,solve
from GeometryWriter import write_geometry

root=WORKER.parent
label,seed=sys.argv[1:3]
case=WORKER/'cases'/label/seed
meta=json.loads((case/'receipt.json').read_bytes())
pins=tuple(tuple(r) for r in meta['units'])
assert pins[:7]==PINS and meta['verdict']=='UNSAT_INDEPENDENT_RUP_REPLAY'
solve.PINS=pins
solve.geometric_cnf.FIXED=pins
solve.VARS,solve.ROWS=solve.geometric_cnf.instance()
tmp=case/'geometry.lean'
counts=write_geometry(case/meta['file'],pins,TARGET,tmp)
base=tmp.read_text()
suffix=(WORKER/'DirectSuffix.lean').read_text()
parent=TARGET.rsplit('.',1)[0]
parentmodule='OMAReductions.R_'+parent.replace('.','_')
proofid=TARGET
if label!='root':
    a,b,c,positive=pins[-1]
    assert len(pins)==8
    child='H2' if positive else 'H1'
    split=TARGET+'.R1'
    ns='OMA.R_'+split.replace('.','_')
    assert base.splitlines()[0]=='import '+parentmodule
    base=base.replace('import '+parentmodule,'import OMAReductions.R_'+split.replace('.','_'),1)
    suffix=suffix.split('def baseUnits',1)[0]+'end W389Bridge\n\n'+f"""theorem OMA.solution : {ns}.{child} := by
  intro g
  dsimp only
  intro hp no5 _ no6 hbase hbranch h7
  obtain ⟨h0, h1, h2, h3, h4⟩ := hbase
  obtain ⟨h5, h6⟩ := hbranch
  apply W389Bridge.outcomeToJoined g hp no5 no6
  apply W93Geom.finiteOutcome g hp
  intro u hu
  simp only [W93Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
"""
    proofid=split+'.'+child
out=case/'candidate.lean'
out.write_text(base+'\n'+suffix)
s=out.read_bytes()
assert not re.search(rb'\b(?:sorry|admit|axiom|native_decide|unsafe|extern)\b',s)
audit=dict(problem=proofid,path='proofs/'+proofid+'.lean',source_bytes=len(s),sha256=hashlib.sha256(s).hexdigest(),blob=hashlib.sha1(b'blob '+str(len(s)).encode()+b'\0'+s).hexdigest(),units=pins,case=label,seed=seed,cnf_sha256=meta['input_sha256'],**counts)
(case/'candidate.json').write_text(json.dumps(audit,indent=2)+'\n')
print(label,seed,len(s),audit['sha256'],flush=True)
