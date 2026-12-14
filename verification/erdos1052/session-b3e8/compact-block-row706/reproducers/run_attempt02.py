#!/usr/bin/env python3
"""Check a compact conjunction of all exact row706 segment obligations.

This is an assembly representation experiment, not a new row claim.
Every original cursor, fuel, filter, mode, cutoff and endpoint is retained.
"""
import hashlib
import importlib.util
import json
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True
root = Path(__file__).resolve().parent
workspace = root.parent.parent
project = root/'project-02'
project.mkdir(parents=True,exist_ok=True)
sources = [
    (workspace/'h3-work/packed-path-b3e8/inputs/Composition.lean',
     'lemmas/H3ResidualF2f3/Composition.lean',
     'ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b'),
    (workspace/'h3-work/packed-path-b3e8/inputs/Adapter.lean',
     'lemmas/H3SegmentedF2f3/Adapter.lean',
     '3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f'),
    (workspace/'h3-work/rows706-708-b3e8/actual/row706/proof/lemmas/E1052SessionB3e8/Row706/Cursors.lean',
     'lemmas/E1052SessionB3e8/Row706/Cursors.lean',
     '9fdaf2a8f8d80a9d89c13ea5dcdb2d9d822128bcf2f1c0fa811143e940a01df4')]
for path,relative,expected in sources:
    data=path.read_bytes()
    assert hashlib.sha256(data).hexdigest()==expected
    target=project/relative
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_bytes(data)
original_dir=sources[2][0].parent
fuels=[]
for i in range(27):
    original=(original_dir/f'Segment{i:02d}.lean').read_text()
    match=re.search(r'70368744177664\s+(\d+)\s+cursor(\d+)\s+cursor(\d+)\s*=\s*true',original)
    assert match and int(match[2])==i and int(match[3])==i+1
    fuels.append(int(match[1]))
code='''import lemmas.E1052SessionB3e8.Row706.Cursors

/-! A source-size experiment with all 27 original row706 checks.
Session sess-20261214-0606-b3e8. Original row and residual-interface credits
are preserved in the unchanged imported sources. No transition is omitted. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052H3B3e8.BlockExperiment
open E1052SessionB3e8.Row706 H3ResidualF2f3 H3SegmentedF2f3

def cursors : List Cursor := [CURSORS]
def fuels : List Nat := [FUELS]
def test (i : Nat) : Bool :=
  checkSegment WitegSingleExceptions.filter 15569 53 .ordinary
    70368744177664 (fuels.getD i 0)
    (cursors.getD i ([], 0)) (cursors.getD (i+1) ([], 0))
def Claims (first : Nat) : Nat → Prop
  | 0 => True
  | count+1 => test first = true ∧ Claims (first+1) count

theorem all_original_checks : Claims 0 27 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

#print axioms all_original_checks
end E1052H3B3e8.BlockExperiment
'''.replace('CURSORS',', '.join(f'cursor{i:02d}' for i in range(28))).replace('FUELS',', '.join(map(str,fuels)))
(project/'BlockChecksB3e8.lean').write_text(code)
verifier=workspace/'math-work/verification/erdos1052/session-b3e8/row688/verify.py'
assert hashlib.sha256(verifier.read_bytes()).hexdigest()=='d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044'
core=workspace/'h3-inputs/PureNumericDefault.olean'
assert hashlib.sha256(core.read_bytes()).hexdigest()=='17d6165e17493bfb30a5eff642ed152c886213d6f3b9c8b9f805c6779833f9b9'
spec=importlib.util.spec_from_file_location('b3e8_unchanged_recorder',verifier)
v=importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
out=root/'attempt-02'
out.mkdir()
toolchain=workspace/'toolchain/lean-4.33.1-linux'
env={'PATH':str(toolchain/'bin')+':/usr/bin:/bin','LEAN_PATH':str(project)+':'+str(workspace/'h3-inputs'),'LANG':'C.UTF-8'}
rec=v.Recorder(out,project,env,3500)
v.write_json(out/'source-binding.json',{'session_id':'sess-20261214-0606-b3e8',
    'original_run':49243525594,'original_control':'77ea723ef5d737cd4e48dcd518d3c2649f85d307',
    'fuels':fuels,'original_cursors_unchanged':True,'all27_original_segments_retained':True,
    'sources':[{'path':r,'sha256':h} for _,r,h in sources],
    'new_source_sha256':hashlib.sha256(code.encode()).hexdigest(),
    'new_source_bytes':len(code.encode()),'preverified_core_object_sha256':hashlib.sha256(core.read_bytes()).hexdigest(),
    'whole_H3_proved':False,'stock_verdict':None})
rec.run('lean-version',['lean','--version'],30)
modules=['lemmas.H3ResidualF2f3.Composition','lemmas.H3SegmentedF2f3.Adapter',
         'lemmas.E1052SessionB3e8.Row706.Cursors','BlockChecksB3e8']
for module in modules:
    path=module.replace('.','/')
    rec.run('compile-'+module,['lean','--trust=0','-M3500','-j1','-DElab.async=false',
        '-DwarningAsError=true','--json','-o',path+'.olean',path+'.lean'],300)
    rec.run('kernel-'+module,['leanchecker','-v',module],300)
audits=v.parse_axioms(rec.text(rec.commands[-2],'stdout'),
    ['E1052H3B3e8.BlockExperiment.all_original_checks'])
result={'schema':'e1052-row706-conjunction-experiment-v1','session_id':'sess-20261214-0606-b3e8',
    'status':'ALL27_ORIGINAL_CHECKS_IN_ONE_THEOREM_KERNEL_VERIFIED','commands':len(rec.commands),
    'axiom_reports':audits,'source_bytes':len(code.encode()),'row706_previously_proved':True,
    'new_row_closures_supplied':0,'residual_composition_not_yet_rewritten':True,
    'whole_H3_proved':False,'stock_verdict':None}
v.write_json(out/'result.json',result)
print(json.dumps(result),flush=True)
