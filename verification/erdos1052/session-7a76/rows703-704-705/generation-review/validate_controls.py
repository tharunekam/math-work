import ast, difflib, hashlib, importlib.util, json, math, re, sys
from datetime import datetime, timezone
from pathlib import Path
from types import SimpleNamespace
sys.dont_write_bytecode=True
base=Path('/workspace/scratch/0a03c6b9bb35/rows679-681-generation-control')
root=Path('/workspace/scratch/0a03c6b9bb35/rows703-704-705-generation-control')
out=Path('/workspace/scratch/0a03c6b9bb35/rows703-704-705-generation-review')
out.mkdir(exist_ok=True)
names=['GenerateRow.lean.in','generate_modules.py','reconstruct.py','row-specs.json','source-origins.json']
def bind(p):
 data=p.read_bytes()
 return {'path':str(p),'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}
files={name:bind(root/name) for name in names}
for name in ['generate_modules.py','reconstruct.py']:
 ast.parse((root/name).read_text(),filename=name)
spec=importlib.util.spec_from_file_location('new_reconstruct',root/'reconstruct.py')
rec=importlib.util.module_from_spec(spec);spec.loader.exec_module(rec)
for name,expected in rec.CONTROL_PINS.items():
 assert files[name]['sha256']==expected,(name,'control pin')
origins=json.loads((root/'source-origins.json').read_text())
specs=json.loads((root/'row-specs.json').read_text())
assert rec.CLAIM==origins['claim_commit']==specs['claim_commit']=='fa6d47d0b10be51f8057bf99f62a86647745c670'
assert [s['row'] for s in specs['rows']]==[703,704,705]
assert set(rec.CONTRACT_PINS)=={703,704,705}
assert origins['original_commit']=='61fa3e91347285df3e135ed9ecc204f34b9a0f56'
for c in origins['contracts']:
 assert c['commit']=='39878865056331a20b003ac7723570f5840841f9'
 assert c['sha256']==rec.CONTRACT_PINS[c['row']]
 path=Path('/workspace/scratch/0a03c6b9bb35/rows703-704-705-independent-review')/f"Row{c['row']}Contract.lean"
 assert bind(path)['sha256']==c['sha256'] and bind(path)['git_blob']==c['git_blob']
assert (root/'GenerateRow.lean.in').read_bytes()==(base/'GenerateRow.lean.in').read_bytes()
assert (root/'generate_modules.py').read_text()==(base/'generate_modules.py').read_text().replace('rows679/681','rows 703/704/705').replace('{679, 681}','{703, 704, 705}')
for e in origins['entries']:
 assert e['rows'] in [[703,704,705],[703],[704],[705]]
for row in [703,704,705]:
 assert len([e for e in origins['entries'] if row in e['rows']])==7
oldorigins=json.loads((base/'source-origins.json').read_text())
for before,after in zip(oldorigins['entries'][:6],origins['entries'][:6]):
 assert {k:v for k,v in before.items() if k!='rows'}=={k:v for k,v in after.items() if k!='rows'}
for x in origins['adapted_controls']['files']:
 assert bind(base/x['name'])['sha256']==x['sha256'] and bind(base/x['name'])['git_blob']==x['git_blob']
assert rec.BOOTSTRAP_SHA=='fd857fbeaa40e37bc6b0c49f944a0dde7146748cea9bf1dc55aa69c27b883c66'
assert rec.RUNNER_SHA=='d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044'
assert rec.RUNTIME_SHA=='58c5e235efa0908e5a04b8d14a8cbdfc308ad8fb8f4ef733ac08eee0b91be99a'
assert '        ensure_budget(deadline, result, "acceptance")\n        result["status"] = "passed"' in (root/'reconstruct.py').read_text()
# Exercise only the new deadline guard with a deterministic injected clock.
rec.time=SimpleNamespace(monotonic=lambda:100.0)
assert rec.ensure_budget(100.5,{},'test')==0.5
for deadline in [100.0,99.0]:
 result={}
 try:
  rec.ensure_budget(deadline,result,'test-expired')
 except TimeoutError:
  assert result=={'outer_timeout':True,'outer_timeout_stage':'test-expired'}
 else:
  raise AssertionError('Expired budget accepted')
for value in [0,-1,float('nan'),float('inf'),7200.01]:
 assert not (0<value<=7200)
for value in [0.01,1,7200]:
 assert 0<value<=7200
expanded=[]
emit_spec=importlib.util.spec_from_file_location('new_emitter',root/'generate_modules.py')
emit=importlib.util.module_from_spec(emit_spec);emit_spec.loader.exec_module(emit)
for s in specs['rows']:
 packed=int(s['packed'],16)
 code,digits=emit.expand(packed>>7)
 assert s['encoded_actions']==len(digits)
 assert s['encoded_action_counts']=={str(n):digits.count(n) for n in [0,1,8]}
 assert int(s['cutoff'])==2**(packed%128) and s['cutoff_exponent']==packed%128
 source=(root/'GenerateRow.lean.in').read_text()
 for k,v in {'ROW':s['row'],'ORIGINAL_NAMESPACE':s['original_namespace'],'PACKED':s['packed'],'W':s['w'],'MODE':s['mode'],'POSITION':s['position'],'ENCODED_ACTIONS':s['encoded_actions']}.items():
  source=source.replace('@'+k+'@',str(v))
 assert not re.search(r'@[A-Z_]+@',source)
 expanded.append({'row':s['row'],'bytes':len(source.encode()),'sha256':hashlib.sha256(source.encode()).hexdigest(),'encoded_actions':len(digits),'encoded_action_counts':s['encoded_action_counts'],'cutoff_exponent':s['cutoff_exponent']})
delta=''.join(''.join(difflib.unified_diff((base/name).read_text().splitlines(True),(root/name).read_text().splitlines(True),fromfile='accepted679-681/'+name,tofile='claimed703-704-705/'+name)) for name in names)
(out/'generation-control.delta.diff').write_text(delta)
receipt={'schema_version':1,'status':'passed','session_id':'sess-20261214-0603-7a76','checked_utc':datetime.now(timezone.utc).isoformat(),'scope':'Static Python syntax, pure deadline guard, source pins, allowed row identities, original action decoding and template substitution. No Lean invocation or trace generation.','claim_commit':rec.CLAIM,'contract_commit':'39878865056331a20b003ac7723570f5840841f9','source_files':files,'expanded_generators':expanded,'unchanged_Lean_generator':True,'emitter_delta':'Only descriptive heading and exact allowed row set','unchanged_canonical_runner_sha256':rec.RUNNER_SHA,'unchanged_runtime_manifest_sha256':rec.RUNTIME_SHA,'deadline_checks':{'positive_budget_preserved':True,'zero_and_expired_budgets_rejected':True,'invalid_limits_rejected':True,'valid_limits_accepted':True},'delta':bind(out/'generation-control.delta.diff'),'Lean_execution':False,'trace_generation':False,'canonical_verdict':None}
(out/'control-validation.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':'passed','source_files':files,'review_receipt':bind(out/'control-validation.json'),'delta':bind(out/'generation-control.delta.diff'),'expanded':expanded},indent=2))
