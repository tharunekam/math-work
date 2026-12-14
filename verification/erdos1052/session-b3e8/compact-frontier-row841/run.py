#!/usr/bin/env python3
"""Bounded exact-source compiler, independent kernel and axiom receipt runner."""
import argparse
import hashlib
import importlib.util
import json
import re
import sys
from pathlib import Path

sys.dont_write_bytecode=True
parser=argparse.ArgumentParser()
parser.add_argument('stage',choices=['init','blocks','finish'])
parser.add_argument('--attempt',required=True)
parser.add_argument('--start',type=int,default=0)
parser.add_argument('--count',type=int,default=1)
args=parser.parse_args()
assert re.fullmatch(r'[a-z0-9-]+',args.attempt)
root=Path(__file__).resolve().parent
workspace=root.parent.parent
project=root/'project'
manifest=json.loads((root/'source-manifest.json').read_text())
prefix=manifest['module_prefix']; ns=manifest['namespace']
out=root/args.attempt
out.mkdir()
verifier=workspace/'math-work/verification/erdos1052/session-b3e8/row688/verify.py'
assert hashlib.sha256(verifier.read_bytes()).hexdigest()=='d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044'
spec=importlib.util.spec_from_file_location('b3e8_original_recorder',verifier)
v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
toolchain=workspace/'toolchain/lean-4.33.1-linux'
def check_bindings():
    bound=[]
    for rel,h in v.BINARY_SHA256.items():
        path=toolchain/rel;b=path.read_bytes()
        assert hashlib.sha256(b).hexdigest()==h
        bound.append({'path':str(path),'bytes':len(b),'sha256':h})
    core=workspace/'h3-inputs/PureNumericDefault.olean';b=core.read_bytes()
    assert hashlib.sha256(b).hexdigest()=='17d6165e17493bfb30a5eff642ed152c886213d6f3b9c8b9f805c6779833f9b9'
    bound.append({'path':str(core),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()})
    for s in manifest['sources']:
        b=(project/s['path']).read_bytes()
        assert len(b)==s['bytes'] and hashlib.sha256(b).hexdigest()==s['sha256'],s['path']
    return bound
v.write_json(out/'runtime-and-core-before.json',check_bindings())
v.write_json(out/'source-manifest.json',manifest)
for s in manifest['sources']:
    p=out/'source-snapshot'/s['path'];p.parent.mkdir(parents=True,exist_ok=True)
    p.write_bytes((project/s['path']).read_bytes())
env={'PATH':str(toolchain/'bin')+':/usr/bin:/bin',
     'LEAN_PATH':str(project)+':'+str(workspace/'h3-inputs'),'LANG':'C.UTF-8'}
rec=v.Recorder(out,project,env,3500)
rec.run('lean-version',['lean','--version'],30)
assert '819816b2' in rec.text(rec.commands[-1],'stdout') and '4.33.1' in rec.text(rec.commands[-1],'stdout')
if args.stage=='init':
    todo=[('lemmas.H3ResidualF2f3.Composition',[]),('lemmas.H3SegmentedF2f3.Adapter',[]),
          ('lemmas.E1052Session9a73.Frontier',[]),('PackedPathB3e8',[]),
          (prefix+'.Defs',[ns+'.claims_preserve_frontier']),
          (prefix+'.InputGuard',manifest['input_guard_axiom_names'])]
elif args.stage=='blocks':
    assert 0<=args.start<15 and 1<=args.count<=15 and args.start+args.count<=15
    todo=[(prefix+f'.Block{i:02d}',[ns+f'.block{i:02d}']) for i in range(args.start,args.start+args.count)]
else:
    todo=[(prefix+'.Final',manifest['final_axiom_names']),
          (prefix+'.OriginalGuard',[ns+'.OriginalGuard.'+n for n in ['position_exact','accepted_exact','closed_exact']])]
audits=[]
for module,names in todo:
    p=module.replace('.','/')
    rec.run('compile-'+module,['lean','--trust=0','-M3500','-j1','-DElab.async=false',
        '-DwarningAsError=true','--json','-o',p+'.olean',p+'.lean'],300)
    text=rec.text(rec.commands[-1],'stdout')
    diagnostics=[json.loads(line) for line in text.splitlines() if line.strip().startswith('{')]
    assert all(d.get('severity') not in ('error','warning') for d in diagnostics)
    if names:audits+=v.parse_axioms(text,names)
    rec.run('kernel-'+module,['leanchecker','-v',module],300)
v.write_json(out/'runtime-and-core-after.json',check_bindings())
v.write_json(out/'native-object-bindings.json',v.object_bindings(project))
result={'schema':'e1052-row841-compact-block-local-result-v1','session_id':'sess-20261214-0606-b3e8',
 'stage':args.stage,'attempt':args.attempt,'status':'ALL_REQUESTED_MODULES_STRICTLY_COMPILED_AND_KERNEL_REPLAYED',
 'modules':[m for m,_ in todo],'commands':len(rec.commands),'axiom_reports':audits,
 'first_block':args.start if args.stage=='blocks' else None,
 'block_count':args.count if args.stage=='blocks' else None,
 'new_row_closures_supplied':0,'row841_already_proved':True,'full_H3_proof':False,'stock_verdict':None}
v.write_json(out/'result.json',result)
print(json.dumps({k:v for k,v in result.items() if k!='axiom_reports'}|{'axiom_reports':len(audits)}),flush=True)
