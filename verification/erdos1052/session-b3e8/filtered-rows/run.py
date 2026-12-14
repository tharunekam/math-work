#!/usr/bin/env python3
"""Verify exact finite row filtering with the unchanged bounded recorder."""
import hashlib
import importlib.util
import json
import sys
from pathlib import Path
sys.dont_write_bytecode=True
root=Path(__file__).resolve().parent
workspace=root.parent.parent
project=root/'project'
out=root/'attempt-01';out.mkdir()
source=project/'FilteredRowsB3e8.lean'
vpath=workspace/'math-work/verification/erdos1052/session-b3e8/row688/verify.py'
assert hashlib.sha256(vpath.read_bytes()).hexdigest()=='d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044'
spec=importlib.util.spec_from_file_location('b3e8_recorder',vpath)
v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
toolchain=workspace/'toolchain/lean-4.33.1-linux'
for rel,h in v.BINARY_SHA256.items():assert hashlib.sha256((toolchain/rel).read_bytes()).hexdigest()==h
assert hashlib.sha256((workspace/'h3-inputs/PureNumericDefault.olean').read_bytes()).hexdigest()=='17d6165e17493bfb30a5eff642ed152c886213d6f3b9c8b9f805c6779833f9b9'
(out/'FilteredRowsB3e8.lean').write_bytes(source.read_bytes())
v.write_json(out/'source-binding.json',v.binding(source.read_bytes()))
env={'PATH':str(toolchain/'bin')+':/usr/bin:/bin','LEAN_PATH':str(project)+':'+str(workspace/'h3-inputs'),'LANG':'C.UTF-8'}
rec=v.Recorder(out,project,env,3500)
rec.run('lean-version',['lean','--version'],30)
rec.run('compile-FilteredRowsB3e8',['lean','--trust=0','-M3500','-j1','-DElab.async=false','-DwarningAsError=true','--json','-o','FilteredRowsB3e8.olean','FilteredRowsB3e8.lean'],300)
rec.run('kernel-FilteredRowsB3e8',['leanchecker','-v','FilteredRowsB3e8'],300)
names=['allClosed_each','closed_in_of_filter','ordinary_filter_10321','holes_filter_10321','ordinary_at_10321','holes_at_10321']
audits=v.parse_axioms(rec.text(rec.commands[-2],'stdout'),['E1052SessionB3e8.FilteredRows.'+n for n in names])
result={'schema':'e1052-exact-filtered-row-transport-v1','session_id':'sess-20261214-0606-b3e8',
 'status':'GENERIC_FILTER_TRANSPORT_AND_EXACT_10321_FILTERS_KERNEL_VERIFIED','commands':3,'axiom_reports':audits,
 'ordinary_filter_empty':True,'six_hole_filter_exactly10321':True,
 'six_hole_closure_still_explicit_premise':True,'full_H3_proof':False,'stock_verdict':None}
v.write_json(out/'result.json',result)
print(json.dumps(result),flush=True)
