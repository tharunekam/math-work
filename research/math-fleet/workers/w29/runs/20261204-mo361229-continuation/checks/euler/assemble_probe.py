"""Assemble inherited proofs over the real upstream statement; never use its unproved main."""
from pathlib import Path
import hashlib, json, re, shutil, sys
root=Path(__file__).resolve().parent
out=root/'verification'
modules=['CompletionDecompositionCore','FiniteResidueFields','ClosedPointFactors','PointsOfNorm','ClosedPointMatching','FiniteTypeEquivalence','FiniteTypeDecomposition']
chunks=['import OMAStatements.S_mo_361229\n']
canonical=(root/'canonical/statements/mo-361229.lean').read_text()
for m in modules:
 s=(root/'inherited/lean/current'/(m+'.lean')).read_text()
 if m=='CompletionDecompositionCore':
  front,rest=s.split('namespace OMA.S_mo_361229\n',1)
  block,after=rest.split('end OMA.S_mo_361229',1)
  assert block.strip() in canonical
  s=front+after
 s='\n'.join(l for l in s.splitlines() if not re.match(r'^(module$|(?:public )?import |@\[expose\] public section$|#print axioms )',l))
 chunks.append(s.strip()+'\n')
chunks.append((root/'work/euler/EulerProducts.lean').read_text())
names=['ProfiniteDomain.Decomposition.exists_closedPointMatching','ProfiniteDomain.ArithmeticInvariants.tprod_normFactors_eq','ProfiniteDomain.ArithmeticInvariants.arithmeticEulerProduct_eq']
chunks.extend('#print axioms '+k+'\n' for k in names)
source='\n'.join(chunks);assert source.count('import ')==1 and not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx)\b',source)
(out/'probe.lean').write_text(source)
cfg={'schema_version':1,'mode':'research_only','checker_commit':'2ca7d2f4845b4991546c3ccb44a2289b88c7e0a5','formal_commit':'9097e2f90e66d2f6244209cb1c07f7120d17ec53','target_id':'mo-361229','source_input':'probe.lean','source_sha256':hashlib.sha256(source.encode()).hexdigest(),'import_module':'OMAStatements.S_mo_361229','timeout_seconds':900,'expected_prerequisite':{'path':'statements/mo-361229.lean','git_blob':'0ec1853d52ffe5390d61cb3945f2c1a89d3907ef'},'purpose':'Recheck seven preserved modules against canonical definitions, then check norm-preserving reindexing and the complex closed-point Euler product; no final target assertion.','inspect_target_inventory':True,'requested_helper_axiom_reports':names}
(out/'probe_request.json').write_text(json.dumps(cfg,indent=2)+'\n')
print(len(source.encode()),cfg['source_sha256'])
