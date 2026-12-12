#!/usr/bin/env python3
"""Independent static E107 gate review; never executes a checker or edits inputs."""
from pathlib import Path
import ast
import copy
import datetime
import difflib
import hashlib
import json
import subprocess
import yaml

ROOT = Path('/workspace/scratch/68e06c5b6da3')
WORK = ROOT/'math-work'
GATE = WORK/'verification/e107-reduced-9538/session-n2xr/canonical-interface/gate'
OUT = Path(__file__).resolve().parent
SESSION = 'sess-20261211-2304-n2xr'
OLD_SESSION = 'sess-20261211-2248-l8f5'
CLAIM = 'd5634281e109681bac2c341ca4b1e37b86064e0e'
BASE = 'e1153699066dbbc514af8075a7af96bf1d6ac733'
WORKFLOW = '.github/workflows/e107-canonical-n2xr.yml'
GATE_PATH = 'verification/e107-reduced-9538/session-n2xr/canonical-interface/gate'
TOOLS = '83f9c965455be41ed173b8ee5ab2ce9eae341a31'
DATA = '5830d85bc1e58a2bf0ed553f725d1fe3efd1589d'
SOURCES = {
 'root':('Root.lean',330552,'b3f11c1beb3f2f7b0fd15175474352308709280d3eb08fa1e9f16cbda751ec4b','66aa13f11663587681fd3c25617f647523512aea'),
 'child':('Child.lean',98762,'09271e20a35a25b673f43b5654db0f264a9dc360d642fdc267ef21eea5c2a143','2bfbe76496c645ad6b5f33191d0770516944891b'),
 'leaf':('Leaf.lean',2862,'4cdca27ecef91eb0f668ad27cd520078255b5d0772e4acec1fe81abd2c5d2111','076297824632374a679ecee50391e5d28d252c3c'),
}

def fp(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
  'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def js(p): return json.loads(p.read_bytes())

def delta(a,b,path=''):
 if isinstance(a,dict) and isinstance(b,dict):
  rows=[]
  for k in sorted(set(a)|set(b)): rows += delta(a.get(k),b.get(k),path+'/'+k)
  return rows
 if isinstance(a,list) and isinstance(b,list) and len(a)==len(b):
  rows=[]
  for i,(x,y) in enumerate(zip(a,b)): rows += delta(x,y,path+'/'+str(i))
  return rows
 return [] if a==b else [{'path':path,'before':a,'after':b}]

def resolved(item):
 assert item['status']=='fulfilled',item
 value=item['value']; r=value['result']; assert not r.get('isError'),r
 return value,r['structuredContent']

def decoded_rows(p):
 rows={}
 for item in js(p)['results']:
  value,s=resolved(item); rows[value['key']]=json.loads(s['content'])
 return rows

def main():
 owned_inputs = [p for p in GATE.rglob('*') if p.is_file()]
 owned_inputs += [WORK/'lemmas/E107CanonicalN2xr'/v[0] for v in SOURCES.values()]
 before={str(p.relative_to(ROOT)):fp(p.read_bytes()) for p in sorted(owned_inputs)}
 baseline={}
 baseline_meta={}
 file_map={'driver':'check.py','request':'request.json','workflow':'workflow.yml'}
 rb=js(OUT/'immutable-baseline-readbacks.json')
 assert rb['ref']=='c5ebfd9ef12852631f1f28a64358ab20240c2762'
 for item in rb['results']:
  value,s=resolved(item); raw=s['content'].encode(); key=value['key']
  assert fp(raw)['git_blob']==s['sha']
  assert raw==(GATE/'baseline'/file_map[key]).read_bytes()
  baseline[key]=raw; baseline_meta[key]=fp(raw)
 assert len(baseline)==3
 old=json.loads(baseline['request']); request=js(GATE/'request.json')
 driver=(GATE/'check.py').read_bytes(); workflow=(GATE/'e107-canonical-n2xr.yml').read_bytes()
 assert baseline['driver'].count(OLD_SESSION.encode())==1
 expected_driver=baseline['driver'].replace(OLD_SESSION.encode(),SESSION.encode())
 assert driver==expected_driver,'Driver contains changes beyond the sole session literal'
 assert driver.replace(SESSION.encode(),OLD_SESSION.encode())==baseline['driver']
 assert ast.dump(ast.parse(driver.decode().replace(SESSION,OLD_SESSION)),include_attributes=False)==ast.dump(ast.parse(baseline['driver'].decode()),include_attributes=False)
 prepared=js(GATE/'preparation-review.json')
 assert prepared['files']=={n:fp((GATE/n).read_bytes()) for n in ['check.py','request.json','e107-canonical-n2xr.yml']}
 expected=copy.deepcopy(old)
 expected['session']=SESSION;expected['claim_commit']=CLAIM;expected['workflow_path']=WORKFLOW
 expected['scope']='Exact genuine canonical root interface, meaningful singleton21/rest child reduction, and original sample21 trace leaf after the single all_goals continuation repair. This verifies the interface chain, not all canonical990 leaves or the full problem.'
 expected['upstream']['commit']=BASE;expected['upstream']['tools_tree']=TOOLS
 merger=[r for r in expected['upstream']['trusted_files'] if r['path']=='tools/merger_loop.sh']
 assert len(merger)==1 and merger[0]['git_blob']=='9b70c841b1be29c11337d2a1c85eeed3f2c591a3' and merger[0]['bytes']==102164
 merger[0].update(git_blob='84d00f43a780d8cb7129dd3b7a584b2dc5bd19be',bytes=105345)
 maps=[]; source_checks=[]
 for row in expected['stages']:
  name,length,sha,blob=SOURCES[row['id']]
  dest='lemmas/E107CanonicalN2xr/'+name; raw=(WORK/dest).read_bytes()
  assert fp(raw)=={'bytes':length,'sha256':sha,'git_blob':blob}
  old_stage=next(r for r in old['stages'] if r['id']==row['id'])
  original=(GATE.parent/'original'/name).read_bytes()
  assert fp(original)=={k:old_stage[k] for k in ['bytes','sha256','git_blob']}
  if row['id']=='root':
   old_t=b'(simp_all [Row.lits, Satisfied, Atom.value]; grind)'
   new_t=b'(simp_all [Row.lits, Satisfied, Atom.value]; all_goals grind)'
   assert original.count(old_t)==1 and raw==original.replace(old_t,new_t,1)
  else: assert raw==original
  maps.append((row['source_path'],dest))
  row.update(source_path=dest,bytes=length,sha256=sha,git_blob=blob)
  source_checks.append({'id':row['id'],'path':dest,**fp(raw),'exact_original_binding':True})
 expected['provenance'].update(repair_session=SESSION,repair_claim_commit=CLAIM,
  repair_original_worker='c5ebfd9ef12852631f1f28a64358ab20240c2762',
  repair='Only all_goals plus its following space is inserted at original root line2817; all other three-source bytes and original credits remain unchanged.')
 assert request==expected,'Unexpected request field change'
 changes=delta(old,request)
 assert len(changes)==18 and changes==prepared['request_changes']
 protected=['schema','enabled','runtime','canonical','audit','execution']
 assert all(old[k]==request[k] for k in protected)
 for a,b in zip(old['stages'],request['stages']):
  excluded={'source_path','bytes','sha256','git_blob'}
  assert {k:v for k,v in a.items() if k not in excluded}=={k:v for k,v in b.items() if k not in excluded}
 assert request['runtime']['commit']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
 assert request['runtime']['lean_commit']=='819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
 assert request['runtime']['mathlib_commit']=='0df444a360eaa60ab8c11dca51a86af692955474'
 maps += [('/lemmas/E107CanonicalL8f5/candidate/','/lemmas/E107CanonicalN2xr/'),
  ('verification/e107-reduced-9538/session-l8f5/canonical/gate',GATE_PATH),
  ('e107-canonical-l8f5','e107-canonical-n2xr'),('real child l8f5','real child n2xr'),
  (old['upstream']['commit'],BASE)]
 transformed=baseline['workflow'].decode()
 for a,b in maps:
  assert a in transformed
  transformed=transformed.replace(a,b)
 assert transformed.encode()==workflow,'Workflow contains unreviewed changes'
 reversed_workflow=workflow.decode()
 for a,b in reversed(maps): reversed_workflow=reversed_workflow.replace(b,a)
 assert reversed_workflow.encode()==baseline['workflow']
 # BaseLoader preserves the literal YAML "on" key and scalar spelling.
 parsed=yaml.load(workflow.decode(),Loader=yaml.BaseLoader)
 assert parsed['on']['push']['branches']==['swarm/problem-Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2']
 assert set(parsed['on']['push']['paths'])=={GATE_PATH+'/check.py',GATE_PATH+'/request.json',WORKFLOW,*[r['source_path'] for r in request['stages']]}
 assert parsed['permissions']=={'contents':'read'}
 job=parsed['jobs']['canonical'];assert job['timeout-minutes']=='335'
 assert job['env']=={'DRIVER':GATE_PATH,'LEAN_NUM_THREADS':'1','MALLOC_ARENA_MAX':'1'}
 steps=job['steps']; shell_results=[]
 for i,step in enumerate(steps):
  if 'run' in step:
   proc=subprocess.run(['bash','-n'],input=step['run'].encode(),capture_output=True)
   assert proc.returncode==0,(i,proc.stderr.decode())
   shell_results.append({'step':i,'name':step['name'],'bash_syntax_exit':0})
 checkout=[x for x in steps if x.get('uses','').startswith('actions/checkout@')]
 assert len(checkout)==3 and all(x['uses']=='actions/checkout@11d5960a326750d5838078e36cf38b85af677262' and x['with']['persist-credentials']=='false' for x in checkout)
 assert checkout[1]['with']['repository']=='lefttosolve2/open-math-agents' and checkout[1]['with']['ref']==BASE
 assert checkout[2]['with']['repository']=='google-deepmind/formal-conjectures' and checkout[2]['with']['ref']==request['runtime']['commit']
 assert steps[-1]['if']=='always()' and steps[-1]['uses']=='actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02'
 assert steps[-1]['with']['if-no-files-found']=='error' and steps[-1]['with']['retention-days']=='30'
 native_policy=request['execution']; assert native_policy['strict_compiler_flags']==['--root=.','-j1','-M24000','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false','-DrelaxedAutoImplicit=false','--json']
 tools_data=js(OUT/'independent-tools-readbacks.json')
 tool_trees=[]
 for item in tools_data['raw']:
  value,s=resolved(item); tree=json.loads(s['content']);assert tree['sha']==value['sha'] and tree['truncated'] is False
  tool_trees.append(tree)
 assert [t['sha'] for t in tool_trees]==[old['upstream']['tools_tree'],TOOLS]
 assert all(len(t['tree'])==93 for t in tool_trees)
 keyed=[{r['path']:r for r in t['tree']} for t in tool_trees]
 assert set(keyed[0])==set(keyed[1])
 changed=[p for p in keyed[0] if keyed[0][p]!=keyed[1][p]]
 assert changed==['merger_loop.sh']
 canonical=decoded_rows(OUT/'immutable-canonical-readbacks.json')
 assert canonical['canonical_commit']['sha']==BASE
 assert canonical['canonical_commit']['tree']['sha']==canonical['canonical_root']['sha']=='e2a35358cbed4c66d7e1abb91fbeb105849605d3'
 assert not canonical['canonical_root']['truncated'] and not canonical['data_tree']['truncated']
 roots={x['path']:x for x in canonical['canonical_root']['tree']}
 assert roots['tools']['sha']==TOOLS and roots['data']['sha']==DATA==canonical['data_tree']['sha']
 actual_inputs={'tools/'+k:v for k,v in keyed[1].items()}
 actual_inputs.update({'data/'+x['path']:x for x in canonical['data_tree']['tree']})
 assert len(request['upstream']['trusted_files'])==98
 for row in request['upstream']['trusted_files']:
  entry=actual_inputs[row['path']]
  assert entry['type']=='blob' and entry['sha']==row['git_blob'] and entry['size']==row['bytes'],row['path']
 assert {r['path'] for r in request['upstream']['trusted_files'] if r['path'].startswith('tools/')}=={'tools/'+p for p in keyed[1]}
 binding=js(GATE/'canonical-binding.json')
 assert binding['canonical_base']==BASE and binding['tools_tree']==TOOLS and binding['data_tree']==DATA
 canonical_sources=[]
 for row in request['canonical']:
  b=(GATE/'fresh-canonical'/row['path']).read_bytes()
  assert fp(b)=={k:row[k] for k in ['bytes','sha256','git_blob']}
  claimed=next(x for x in binding['canonical'] if x['path']==row['path'])
  assert claimed['full_content_read'] is True and claimed['observed_git_blob']==row['git_blob']
  canonical_sources.append({'path':row['path'],**fp(b),'matches_baseline_source':True})
 absent=binding['exact_target_lookup_results']
 assert len(absent)==4
 assert {r['path'] for r in request['stages']} <= {r['path'] for r in absent}
 assert all(r['result'].get('isError') is True and r['result']['structuredContent']['error_code']=='NOT_FOUND' and str(r['result']['structuredContent']['error_data']['status'])=='404' for r in absent)
 # An exact byte-equivalent driver retains all prior gates, not merely their labels.
 ast_tree=ast.parse(driver)
 top={n.name:n for n in ast_tree.body if isinstance(n,ast.FunctionDef)}
 nested={n.name:n for n in ast.walk(top['main']) if isinstance(n,ast.FunctionDef)}
 expected_helpers=['save','command','snapshot','stock_objects','parse_diagnostics','resolve_object','native']
 assert all(k in nested for k in expected_helpers)
 body=driver.decode()
 required_gates=[
  'need(record["exit_code"] == 0, "Unchanged stock check failed: " + stage)',
  'need(set(used) <= ALLOWED, "Unapproved stock theorem axiom")',
  'need(set(axioms) <= ALLOWED, "Unapproved recursive axiom: " + name)',
  'need([r["name"] for r in reports] == audit_names, "Incomplete ordered public axiom audit")',
  'need(kernel_record["exit_code"] == 0, "Independent kernel failed: " + module)',
  'need(len(summary["native"]) == 4 and all(r["complete"] for r in summary["native"].values()),',
  'return 0 if summary["complete"] else 1',
 ]
 assert all(s in body for s in required_gates)
 assert [r['id'] for r in request['stages']]==['root','child','leaf']
 assert [r['hypothesis_count'] for r in request['stages']]==[4,2,0]
 assert len(request['audit']['axiom_names'])==7 and len(set(request['audit']['axiom_names']))==7
 assert len(request['audit']['examples'])==3
 for name,left,right in [('driver',baseline['driver'],driver),('workflow',baseline['workflow'],workflow)]:
  expected_patch=''.join(difflib.unified_diff(left.decode().splitlines(keepends=True),right.decode().splitlines(keepends=True),fromfile='baseline/'+name,tofile='owned/'+name))
  assert expected_patch.encode()==(GATE/(name+'-adaptation.patch')).read_bytes()
  (OUT/('independent-'+name+'-adaptation.patch')).write_text(expected_patch)
 after={str(p.relative_to(ROOT)):fp(p.read_bytes()) for p in sorted(owned_inputs)}
 assert before==after,'Peer inputs changed during the independent review'
 result={'schema':'independent-e107-static-gate-review-v1','session_id':SESSION,'reviewer':'/root/submission_review',
  'reviewed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
  'status':'PASS_STATIC_GATE_REVIEW_EXECUTION_PENDING','stock_sequence_accepted':False,'strict_native_sequence_accepted':False,
  'canonical_base':BASE,'claim_commit':CLAIM,'original_worker':rb['ref'],'immutable_original_baseline':baseline_meta,
  'candidate_files':prepared['files'],'inputs':before,'driver_exact_single_session_literal_change':True,
  'driver_complete_ast_equal_after_reversal':True,'workflow_exact_reversible_mapping':[{'old':a,'new':b} for a,b in maps],
  'shell_syntax_checks_only':shell_results,'request_field_changes':changes,'protected_fields_unchanged':protected,
  'sources':source_checks,'canonical_sources':canonical_sources,
  'canonical_provenance_scope':'Six full source bytes independently rehashed against immutable baseline pins and the root-fetched canonical evidence. This reviewer also directly fetched the canonical commit/root/data objects and both complete tools trees.',
  'trusted_input_count':98,'complete_tool_entry_count':93,'sole_tools_change':{'path':'merger_loop.sh','before':keyed[0]['merger_loop.sh'],'after':keyed[1]['merger_loop.sh']},
  'data_tree':DATA,'preserved_gates':{'stock_order':['root','child','leaf'],'hypothesis_counts':[4,2,0],
   'strict_compiler_kernel_pairs':4,'ordered_axiom_names':request['audit']['axiom_names'],'exact_type_examples':request['audit']['examples'],
   'execution_policy':native_policy,'runtime':request['runtime'],'always_preserve_success_failure_artifacts':True},
  'peer_inputs_unchanged_during_review':True,'all_990_canonical_leaves_proved':False,'root_problem_proved':False,
  'limits':['Static preparation passed; no Lean command or gate run was executed by this reviewer. All actual stock/native results remain pending.',
   'The original gate worker was rejected on root compilation; it is an unchanged verification baseline, not a previously accepted three-stage result.',
   'leanchecker is a separate replay entry point of the same Lean kernel, not an independently implemented kernel.',
   'Four exact canonical-path 404s are a pinned-base observation from root evidence, not a global filing absence claim.',
   'The workflow remains an inactive draft here. No publication or source mutation was performed.']}
 (OUT/'independent-gate-review.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
 print(json.dumps({'status':result['status'],'files':result['candidate_files'],'request_changes':len(changes),'trusted_inputs':98,'tool_entries':93,'canonical_sources':6},indent=2))

if __name__=='__main__': main()
