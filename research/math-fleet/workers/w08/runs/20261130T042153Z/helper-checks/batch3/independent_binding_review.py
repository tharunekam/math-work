"""Bind batch 3 immutable reviewed bytes; no dispatch or compiler invocation."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json

B=Path('/workspace/scratch/860df6b767a1');T=B/'target-analysis';C=B/'crt-analysis/continuation-0407';O=T/'w08-native-batch3'
def sha(raw):return hashlib.sha256(raw).hexdigest()
def info(p):
 raw=p.read_bytes();return {'path':str(p),'bytes':len(raw),'sha256':sha(raw)}
def js(p):return json.loads(p.read_text())
adapter=B/'open-math-agents/research/math-fleet/workers/w08/helper-verifier/verify.py'
assert sha(adapter.read_bytes())=='b8bbfc9c6580f1dee4e75bf8044f1c204348c2073158ebcc2d8427670b3d8823'
spec=importlib.util.spec_from_file_location('binding_adapter',adapter);v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
raw=(O/'request.json').read_bytes()
assert sha(raw)=='fd17f08969e30b9ab861debfe1ade41e46c2a83462a559789ebe85af88a139ab'
req=v.validate_request(raw);key=v.verification_key(req)
assert key=='42560dfd65aaa0d90f840cd113a889f528a0aa05488f7359ae0824807553b775'
remote=js(O/'INDEPENDENT_REMOTE_INPUTS.json')
assert remote['commit']=='377b3cf31d31fa40a85f1ca50aefee09a0165582'
assert remote['tree']['sha']=='6a8113fac51acc10436d3c58befe733d170a8026'
assert remote['tree']['truncated'] is False
tree={x['path']:x for x in remote['tree']['tree']};texts={x['path']:x['text'] for x in remote['inputs']}
assert len(texts)==8
success_names=set();success_pairs=set();success_ids=set()
for dirname in ['w08-native-run1','w08-native-run2']:
 prior_req=js(T/dirname/'evidence/request.json');prior_result=js(T/dirname/'evidence/result.json')
 good={h['id'] for h in prior_result['helpers'] if h['status']=='kernel_checked'}
 for item in prior_req['helpers']:
  if item['id'] in good:
   success_names.update(d['name'] for d in item['declarations'])
   success_pairs.add((item['source']['sha256'],item['guard']['sha256']))
   success_ids.add(item['id'])
assert len(success_names)==12
expected=[
 ('AlignedLocalThresholdFamily.v3.lean',T,T/'ALIGNED_LOCAL_THRESHOLD_FAMILY_V3_INDEPENDENT_REVIEW.json','cc49b2be441626a53c84a8f7d76949e60933e5de1bd2565214cfed128b2dd748','repair_of_rejected_arbitrary_height_statement'),
 ('SemiprimeRatioBoundary.lean',C,C/'SEMIPRIME_RATIO_BOUNDARY_INDEPENDENT_REVIEW.json','79a0ef3f224bb46c9c4991168899e97a9d16161b27d3a9e3ea2effd5a4f5c1ae','new_local_ratio_necessity'),
 ('SemiprimeExactValuation.v1.lean',T,T/'SEMIPRIME_EXACT_VALUATION_V1_INDEPENDENT_REVIEW.json','ca7084680ce97b97a3fd6a5197624bf7125140995e1fed84f8a1e0756feb7e86','new_exact_local_classification'),
 ('AlignedSemiprimeHeight.lean',C,T/'ALIGNED_SEMIPRIME_HEIGHT_EXACT_TARGET_REVIEW.json','c0db6f7fbcf22f97c83d2715cb20f97b16f7efadc6ad7f90dc56108a6178272e','new_alignment_height_implication')]
assert len(req['helpers'])==len(expected)==4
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
  assert ref['path'].startswith('research/math-fleet/workers/w08/runs/20261130T042153Z/helper-checks/batch3/')
  filename=Path(ref['path']).name;entry=tree[filename]
  assert entry['type']=='blob'
  content=texts[ref['path']].encode();assert content==(directory/filename).read_bytes()
  assert ref['sha256']==review[role]['sha256']
  v.verify_blob(ref,content,entry['mode'],entry['sha'],v.MAX_SOURCE_BYTES if role=='source' else v.MAX_GUARD_BYTES)
  assert len(content)==entry['size'];total+=len(content);data[role]=content
 assembled,audit=v.assembled_bytes(item,data['source'],data['guard'])
 assert sha(assembled)==assembly_sha==review['assembled_sha256']
 assert audit.count(b'#print axioms')==2
 results.append({'id':item['id'],'kind':kind,'source':item['source'],'guard':item['guard'],
  'source_bytes':len(data['source']),'guard_bytes':len(data['guard']),'mode':'100644',
  'declarations':item['declarations'],'assembled_sha256':sha(assembled),'required_actual_reports':2,
  'independent_source_review':info(review_path)})
assert total==45341 and total<=v.MAX_BATCH_BYTES
report={'schema_version':1,'reviewer':'/root/github_status','reviewed_at_utc':datetime.now(timezone.utc).isoformat(),
 'status':'PASS_immutable_request_binding_actual_compiler_artifact_pending','repository':'tharunekam/open-math-agents',
 'request':info(O/'request.json'),'verification_key':key,'source_commit':remote['commit'],'source_tree':remote['tree']['sha'],
 'remote_inputs':info(O/'INDEPENDENT_REMOTE_INPUTS.json'),'adapter':info(adapter),
 'source_guard_bytes_independently_fetched':True,'regular_immutable_blobs_verified':True,
 'helper_count':4,'selected_source_statements':4,'required_actual_axiom_reports':8,'input_bytes':total,'helpers':results,
 'deduplication':{'previous_successful_inputs_requeued':False,'previous_successful_selected_names_requeued':False,
  'successful_helpers_excluded':sorted(success_ids),'prior_distinct_successful_statements':12,
  'family_repair_is_previously_rejected':True,'copied_prefix_declarations_not_selected':True},
 'scope':'One rejected-family repair, a necessary local ratio boundary, exact two-prime valuations/payment, and a conditional height/prime-size implication. No common all-prime endpoint or catalog acceptance is asserted.',
 'source_review_authors':['/root/github_status','/root/exact_target'],
 'compiler_invoked':False,'new_workflow_commit_or_run_invented':False,'github_mutations_by_reviewer':False}
(O/'INDEPENDENT_BINDING_REVIEW.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'verification_key':key,'input_bytes':total,'required_reports':8,'review':info(O/'INDEPENDENT_BINDING_REVIEW.json')},indent=2))
