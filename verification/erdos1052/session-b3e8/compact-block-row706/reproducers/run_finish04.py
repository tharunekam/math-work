#!/usr/bin/env python3
"""Verify residual composition and independent original literal contracts."""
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
prior = json.loads((root/'attempt-02/result.json').read_text())
assert prior['status'] == 'ALL27_ORIGINAL_CHECKS_IN_ONE_THEOREM_KERNEL_VERIFIED'
original = workspace/'h3-work/rows706-708-b3e8/actual/row706/proof/lemmas/E1052SessionB3e8/Row706/Final.lean'
data = original.read_bytes()
assert hashlib.sha256(data).hexdigest() == '406f28fb5bf47c7f9ec96bad608852fa57de2c517f54b63f25a0ab222fdd1bad'
source = data.decode()
guards = []
for name in ('position', 'accepted', 'closed'):
    match = re.search(r'(?ms)^theorem '+name+r'\s*:\s*(.*?)\s*:=', source)
    assert match, name
    typ = match[1]
    guards.append('theorem '+name+'_exact : '+typ+' :=\n  E1052H3B3e8.BlockExperiment.'+name+'\n')
guard = '''import BlockFinishB3e8

/-! Independent unchanged original row706 literal contracts.
Session sess-20261214-0606-b3e8. Types are extracted only from the frozen
original Final source, never from the candidate declarations. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace E1052H3B3e8.BlockGuard
open WitegForest WitegNumericInstructions WitegRejectedCover
''' + '\n'.join(guards) + '''
#print axioms position_exact
#print axioms accepted_exact
#print axioms closed_exact
end E1052H3B3e8.BlockGuard
'''
(project/'BlockGuardB3e8.lean').write_text(guard)
verifier = workspace/'math-work/verification/erdos1052/session-b3e8/row688/verify.py'
assert hashlib.sha256(verifier.read_bytes()).hexdigest() == 'd682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044'
spec = importlib.util.spec_from_file_location('b3e8_recorder', verifier)
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
out = root/'attempt-04-finish'
out.mkdir()
toolchain = workspace/'toolchain/lean-4.33.1-linux'
env = {'PATH':str(toolchain/'bin')+':/usr/bin:/bin',
       'LEAN_PATH':str(project)+':'+str(workspace/'h3-inputs'),'LANG':'C.UTF-8'}
rec = v.Recorder(out, project, env, 3500)
bindings = []
for path in [project/'BlockChecksB3e8.lean',project/'BlockChecksB3e8.olean',
             project/'BlockFinishB3e8.lean',project/'BlockGuardB3e8.lean',
             workspace/'h3-inputs/PureNumericDefault.olean',
             toolchain/'bin/lean',toolchain/'bin/leanchecker']:
    b = path.read_bytes()
    bindings.append({'path':str(path),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()})
v.write_json(out/'source-and-native-binding.json', {'session_id':'sess-20261214-0606-b3e8',
    'original_final_sha256':hashlib.sha256(data).hexdigest(), 'bindings':bindings})
rec.run('lean-version', ['lean','--version'],30)
all_audits = []
for module,names in [('BlockFinishB3e8',['claims_preserve_residual','residual_closed','position','accepted','closed']),
                     ('BlockGuardB3e8',['position_exact','accepted_exact','closed_exact'])]:
    rec.run('compile-'+module, ['lean','--trust=0','-M3500','-j1','-DElab.async=false',
        '-DwarningAsError=true','--json','-o',module+'.olean',module+'.lean'],300)
    rec.run('kernel-'+module, ['leanchecker','-v',module],300)
    ns = 'E1052H3B3e8.BlockExperiment.' if module == 'BlockFinishB3e8' else 'E1052H3B3e8.BlockGuard.'
    all_audits += v.parse_axioms(rec.text(rec.commands[-2],'stdout'),[ns+n for n in names])
for b in bindings:
    assert hashlib.sha256(Path(b['path']).read_bytes()).hexdigest() == b['sha256'], b['path']
result = {'schema':'e1052-row706-conjunction-exact-closure-v1',
    'session_id':'sess-20261214-0606-b3e8', 'status':'ORIGINAL_ROW706_CONTRACTS_AND_COMPACT_COMPOSITION_KERNEL_VERIFIED',
    'commands':len(rec.commands),'axiom_reports':all_audits,
    'all27_original_segment_checks_retained':True,'all_original_literals_unchanged':True,
    'new_row_closures_supplied':0,'row706_previously_proved':True,
    'whole_H3_proved':False,'stock_verdict':None}
v.write_json(out/'result.json',result)
print(json.dumps(result),flush=True)
