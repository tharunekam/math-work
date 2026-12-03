"""Bind batch 4 immutable reviewed bytes; no dispatch or compiler invocation."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json

B=Path('/workspace/scratch/860df6b767a1');T=B/'target-analysis';C=B/'crt-analysis/continuation-0407';O=T/'w08-native-batch4'
def sha(raw):return hashlib.sha256(raw).hexdigest()
def info(p):
 raw=p.read_bytes();return {'path':str(p),'bytes':len(raw),'sha256':sha(raw)}
def js(p):return json.loads(p.read_text())
adapter=B/'open-math-agents/research/math-fleet/workers/w08/helper-verifier/verify.py'
assert sha(adapter.read_bytes())=='b8bbfc9c6580f1dee4e75bf8044f1c204348c2073158ebcc2d8427670b3d8823'
spec=importlib.util.spec_from_file_location('binding_adapter',adapter);v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
raw=(O/'request.json').read_bytes()
assert sha(raw)=='89bd13a9a749cf61eb1621d8103e887529de8445366c879c8aa387c03b3928f8'
req=v.validate_request(raw);key=v.verification_key(req)
assert key=='0991d2c559d0c9456fa0a738eed23374ff4b287361fba56f1c9167ec742623ad'
remote=js(O/'INDEPENDENT_REMOTE_INPUTS.json')
assert remote['commit']=='60fac77eff7dc8305df010e325916f1fdfb82a09'
assert remote['tree']['sha']=='e4a4aacc6795f10b278a073a499c9a7dbd4f33bc'
assert remote['tree']['truncated'] is False
tree={x['path']:x for x in remote['tree']['tree']};texts={x['path']:x['text'] for x in remote['inputs']}
assert len(texts)==4
success_names=set();success_pairs=set();success_ids=set()
for dirname in ['w08-native-run1','w08-native-run2','w08-native-run3']:
 prior_req=js(T/dirname/'evidence/request.json');prior_result=js(T/dirname/'evidence/result.json')
 good={h['id'] for h in prior_result['helpers'] if h['status']=='kernel_checked'}
 for item in prior_req['helpers']:
  if item['id'] in good:
   success_names.update(d['name'] for d in item['declarations'])
   success_pairs.add((item['source']['sha256'],item['guard']['sha256']))
   success_ids.add(item['id'])
assert len(success_names)==16
expected=[
 ('AlignedSemiprimeCriterion.v1.lean',C,T/'ALIGNED_SEMIPRIME_CRITERION_DRAFT_EXACT_TARGET_REVIEW.json','3407a17e470ecf68711c7892fe39f57528eeaea0e5adfd2ac2f761fca087396e','new_conditional_aligned_semiprime_equivalence'),
 ('AlignedPrimePowerExclusion.v1.lean',C,T/'ALIGNED_PRIME_POWER_EXCLUSION_V1_EXACT_TARGET_REVIEW.json','f0f42de05c42b0a2ad3a059b347340f987b0c5609be0c533bd4979987672cb80','new_normalized_prime_power_exclusion')]
assert len(req['helpers'])==len(expected)==2
results=[];total=0;selected=set();pairs=set()
for item,(basename,directory,review_path,assembly_sha,kind) in zip(req['helpers'],expected):
 assert Path(item['source']['path']).name==basename and len(item['declarations'])==1
 review=js(review_path)
 name=item['declarations'][0]['name']
 assert name not in selected and name not in success_names;selected.add(name)
 pair=(item['source']['sha256'],item['guard']['sha256'])
 assert pair not in pairs and pair not in success_pairs;pairs.add(pair)
 data={}
 for role in ['source','guard']:
  ref=item[role];assert ref['commit']==remote['commit']
  assert ref['path'].startswith('research/math-fleet/workers/w08/runs/20261130T042153Z/helper-checks/batch4/')
  filename=Path(ref['path']).name;entry=tree[filename]
  assert entry['type']=='blob'
  content=texts[ref['path']].encode();assert content==(directory/filename).read_bytes()
  assert ref['sha256']==review[role]['sha256']
  v.verify_blob(ref,content,entry['mode'],entry['sha'],v.MAX_SOURCE_BYTES if role=='source' else v.MAX_GUARD_BYTES)
  assert len(content)==entry['size'];total+=len(content);data[role]=content
 assembled,audit=v.assembled_bytes(item,data['source'],data['guard'])
 assert sha(assembled)==assembly_sha==review['transport']['assembled_sha256']
 assert audit.count(b'#print axioms')==2
 results.append({'id':item['id'],'kind':kind,'source':item['source'],'guard':item['guard'],
  'source_bytes':len(data['source']),'guard_bytes':len(data['guard']),'mode':'100644',
  'declarations':item['declarations'],'assembled_sha256':sha(assembled),'required_actual_reports':2,
  'independent_source_review':info(review_path)})
assert total==58070 and total<=v.MAX_BATCH_BYTES
report={'schema_version':1,'reviewer':'/root/github_status','reviewed_at_utc':datetime.now(timezone.utc).isoformat(),
 'status':'PASS_immutable_request_binding_actual_compiler_artifact_pending','repository':'tharunekam/open-math-agents',
 'request':info(O/'request.json'),'verification_key':key,'source_commit':remote['commit'],'source_tree':remote['tree']['sha'],
 'remote_inputs':info(O/'INDEPENDENT_REMOTE_INPUTS.json'),'adapter':info(adapter),
 'source_guard_bytes_independently_fetched':True,'regular_immutable_blobs_verified':True,
 'helper_count':2,'selected_source_statements':2,'required_actual_axiom_reports':4,'input_bytes':total,'helpers':results,
 'deduplication':{'previous_successful_inputs_requeued':False,'previous_successful_selected_names_requeued':False,
  'successful_helpers_excluded':sorted(success_ids),'prior_distinct_successful_statements':16,
  'both_selected_names_new':True,'copied_prefix_declarations_not_selected':True},
 'scope':'A conditional necessary-and-sufficient aligned semiprime criterion and a normalized prime-power obstruction. No common all-prime endpoint or catalog acceptance is asserted.',
 'source_review_authors':['/root/exact_target'],'binding_reviewer':'/root/github_status',
 'compiler_invoked':False,'new_workflow_commit_or_run_invented':False,'github_mutations_by_reviewer':False}
(O/'INDEPENDENT_BINDING_REVIEW.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'verification_key':key,'input_bytes':total,'required_reports':4,'review':info(O/'INDEPENDENT_BINDING_REVIEW.json')},indent=2))
