"""Audit the immutable published nineteen-statement / three-note checkpoint."""
from pathlib import Path, PurePosixPath
from datetime import datetime, timezone
import hashlib, json, re

B=Path('/workspace/scratch/860df6b767a1');T=B/'target-analysis';O=T/'w08-verified-results'
def sha(raw):return hashlib.sha256(raw).hexdigest()
def js(p):return json.loads(p.read_text())
def info(p):return {'path':str(p),'sha256':sha(p.read_bytes()),'bytes':len(p.read_bytes())}
remote=js(O/'PUBLISHED_19_REMOTE_READBACK.json')
assert remote['commit']=='1932497c149d8acab8786ffad8c21d1f0e37f70d'
files={x['name']:x for x in remote['files']}
expected={
 'report':'7797e393eab63ad4c1d28dc03c94b880708f55e284d0bd58ca375265ff4b82b6',
 'sources':'a16ebc0c921df33cab9f395891f072c6260e005215d0e79713b9ca445de7035e',
 'generator':'9861f865ade720dbe0e65ff2d3b1f2bb47e26505b07fb4cb8e07dd03e8f0432c',
 'finite':'2596a9d7673e7e7f0015ead81dd80e8f06e732ca80b7c34ff6ed83e64475ba3c',
 'sharpness':'b7185c3032a59accf871abf0d6932904da092b816fd425e13260d1bce0ef3892',
 'finite-review':'0d39c70e0f385a4e97db6f1f87f53ca1a7a8bd3a612f6f759bb9329350921445',
 'sharpness-review':'d03d6815e9c955ec9a57cb9462e775bb61804c6d1cba99cadda6aa85fdad19ba'}
for name,digest in expected.items():assert sha(files[name]['text'].encode())==digest
sources=json.loads(files['sources']['text']);state=remote['state'];ev=state['evidence']
assert sources['document_sha256']==expected['report']
assert sources['counts']=={'catalog_steps':8,'verified_helper_modules':12,'selected_helper_statements':19,'actual_successful_source_guard_reports':38}
assert state['status']=='eight_exact_steps_accepted_nineteen_helpers_checked_three_quantitative_results_reviewed'
assert state['worker_id']=='w08' and state['active_target'] is None
assert ev['exact_proofs_merged_across_current_and_prior_owned_run']==8
assert ev['new_helper_statements_kernel_checked']==19
assert ev['successful_helper_source_and_guard_reports']==38
assert ev['parent_conjectures_solved']==0
assert ev['verified_results_report']['sha256']==expected['report']
assert ev['verified_results_report']['sources_sha256']==expected['sources']
assert ev['verified_results_report']['ordinary_quantitative_notes']==3

state_runs=state['native_helper_verification_history']+[state['native_helper_verification']]
assert len(state_runs)==len({r['run_id'] for r in state_runs})==6
actual_helpers=[];actual_names=set();actual_reports=0
for n in range(1,7):
 p=T/f'w08-native-run{n}';review=js(p/'INDEPENDENT_RUNTIME_REVIEW.json')
 req=js(p/'evidence/request.json');result=js(p/'evidence/result.json')
 record=next(r for r in state_runs if r['run_id']==int(result['run_id']))
 assert record['workflow_commit']==result['workflow_commit']
 assert record['artifact_id']==review['artifact']['id']
 assert record['artifact_sha256']==sha((p/'artifact.zip').read_bytes())
 assert record['independent_runtime_review_sha256']==sha((p/'INDEPENDENT_RUNTIME_REVIEW.json').read_bytes())
 assert record['aggregate_status']==result['status']
 good={h['id']:h for h in result['helpers'] if h['status']=='kernel_checked'}
 selected=sum(len(h['declarations']) for h in req['helpers'] if h['id'] in good)
 reports=sum(len(h['axioms']) for h in good.values())
 assert record['successful_selected_source_statements']==selected
 assert record['successful_actual_axiom_reports']==reports
 for h in req['helpers']:
  if h['id'] not in good:continue
  published=next(x for x in sources['verified_helper_modules'] if x['id']==h['id'])
  assert published['source']==h['source'] and published['guard']==h['guard']
  assert published['declarations']==h['declarations']
  assert published['selected_statements']==len(h['declarations'])
  assert published['actual_axiom_reports']==len(good[h['id']]['axioms'])
  actual_helpers.append(h['id'])
  for d in h['declarations']:
   assert d['name'] not in actual_names;actual_names.add(d['name'])
 actual_reports+=reports
assert len(actual_helpers)==len(set(actual_helpers))==12 and len(actual_names)==19 and actual_reports==38
assert len(sources['accepted_catalog_steps'])==8
for c in sources['accepted_catalog_steps']:
 assert re.fullmatch('[0-9a-f]{40}',c['merge']) and re.fullmatch('[0-9a-f]{64}',c['proof_sha256'])

refs=dict(re.findall(r'^\[([^\]]+)\]: (.+)$',files['report']['text'],re.M))
used=set(re.findall(r'\]\[([^\]]+)\]',files['report']['text']))
assert used==set(refs) and len(refs)==53
resolved=[]
for ref,role,review_role in [('ordinary2','finite','finite-review'),('ordinary3','sharpness','sharpness-review')]:
 path=str(PurePosixPath(files['report']['path']).parent/refs[ref])
 assert path==files[role]['path']
 review=json.loads(files[review_role]['text'])
 assert review['status'].startswith('PASS') and review['reviewed_note']['sha256']==expected[role]
 assert review.get('compiler_invoked') is False
 note=next(x for x in sources['ordinary_reviewed_results'] if x['note']['repository_path']==path)
 assert note['note']['sha256']==expected[role]
 assert note['independent_universal_review']['sha256']==expected[review_role]
 resolved.append({'reference':ref,'repository_path':path,'sha256':expected[role],
  'immutable_url':'https://github.com/tharunekam/open-math-agents/blob/'+remote['commit']+'/'+path,
  'review_sha256':expected[review_role]})
assert len(sources['ordinary_reviewed_results'])==3
assert not sources['ordinary_results_counted_as_formal'] and not sources['global_endpoint_existence_claimed']

out={'schema_version':1,'reviewer':'/root/github_status','reviewed_at_utc':datetime.now(timezone.utc).isoformat(),
 'status':'PASS_fresh_immutable_published_state_report_sources_and_relative_links_match_reviewed_evidence',
 'repository':'tharunekam/open-math-agents','commit':remote['commit'],
 'remote_readback':info(O/'PUBLISHED_19_REMOTE_READBACK.json'),'published_file_hashes':expected,
 'counts':sources['counts'],'ordinary_reviewed_notes':3,'state_six_runs_match_actual_artifacts':True,
 'all_successful_source_guard_declarations_match_actual_requests':True,
 'relative_links_resolved_at_exact_commit':resolved,'formal_baseline_preserved':True,
 'ordinary_notes_counted_as_formal':False,'global_endpoint_existence_claimed':False,
 'fourth_note_included':False,'github_mutations_by_reviewer':False}
(O/'PUBLISHED_19_INDEPENDENT_REVIEW.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'review':info(O/'PUBLISHED_19_INDEPENDENT_REVIEW.json'),
 'counts':out['counts'],'resolved_relative_links':len(resolved)},indent=2))
