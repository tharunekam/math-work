#!/usr/bin/env python3
"""Actual pure-Init Lean checks using the unchanged accepted process recorder."""
import hashlib
import importlib.util
import json
from pathlib import Path

root = Path(__file__).resolve().parent
workspace = root.parent.parent
verifier = workspace/'math-work/verification/erdos1052/session-b3e8/row688/verify.py'
assert hashlib.sha256(verifier.read_bytes()).hexdigest() == 'd682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044'
spec = importlib.util.spec_from_file_location('b3e8_accepted_recorder', verifier)
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
toolchain = workspace/'toolchain/lean-4.33.1-linux'
out = root/'local-verification'
out.mkdir()
env = {'PATH':str(toolchain/'bin')+':/usr/bin:/bin', 'LEAN_PATH':str(root), 'LANG':'C.UTF-8'}
recorder = v.Recorder(out, root, env, 3500)
recorder.run('lean-version', ['lean','--version'], 30)
for module in ['NumericPackingB3e8','NumericPackingContractsB3e8']:
    recorder.run('compile-'+module, ['lean','--trust=0','-M3500','-j1','-DElab.async=false',
                 '-DwarningAsError=true','--json','-o',module+'.olean',module+'.lean'],300)
    recorder.run('kernel-'+module, ['leanchecker','-v',module],300)
contracts = recorder.text(recorder.commands[3], 'stdout')
targets = [f'E1052H3B3e8.NumericPacking.Contracts.original_{i:03d}' for i in range(922)]
axioms = v.parse_axioms(contracts, targets)
assert len(axioms) == 922 and all(not r['axioms'] for r in axioms)
sources = [{'path':p.name, 'bytes':p.stat().st_size, 'sha256':v.file_digest(p)}
           for p in [root/'NumericPackingB3e8.lean',root/'NumericPackingContractsB3e8.lean']]
result = {'schema':'e1052-numeric-packing-local-verification-v1',
          'session_id':'sess-20261214-0606-b3e8', 'status':'ALL_922_LITERAL_IDENTITIES_KERNEL_VERIFIED',
          'axiom_reports':axioms, 'commands':len(recorder.commands), 'sources':sources,
          'full_table_contracts_verified':False, 'whole_H3_proved':False,'stock_verdict':None,
          'runtime_pins_note':'Local exact compiler; hosted archive-and-runtime-bound gate still required.'}
v.write_json(out/'result.json',result)
print(json.dumps({k:val for k,val in result.items() if k not in ['axiom_reports','sources']}),flush=True)
