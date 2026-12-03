"""Publication-only audit. No runtime rerun, compiler invocation, or new mathematics."""
from pathlib import Path, PurePosixPath
from datetime import datetime, timezone
import hashlib, json, re

B=Path('/workspace/scratch/860df6b767a1');O=B/'target-analysis/w08-verified-results'
def sha(raw):return hashlib.sha256(raw).hexdigest()
def js(path):return json.loads(path.read_text())
def info(path):return {'path':str(path),'bytes':len(path.read_bytes()),'sha256':sha(path.read_bytes())}
snapshot=js(O/'FINAL_PUBLICATION_REMOTE_READBACK.json')
assert snapshot['commit']=='3e7fd19e14c6bb663ec10730912138c33ef9342d'
files={x['name']:x for x in snapshot['files']}
expected={
 'report':'f28fdd236a90af4dff11f795b62392d5fb1f212ec5b2c9ca4e6384da780c5e17',
 'sources':'499743a3615a060ed759a0e33165b2b8837aa808fe173de0b6da82dc204a29f2',
 'final-note':'a7792788c503fa1681cd936067682c56cd0001bf9534a43deea59ad0a3f30370',
 'crt-review':'2386de8467ec0888aade5c155a986e1be19caa6bce60069c4851fb30483eb1e8',
 'root-review':'4090ec5e2f44abd97336877c725f37bc1a5cb5742c3597e5bfacfc488dada7a6'}
for name,digest in expected.items():assert sha(files[name]['text'].encode())==digest
assert files['verification-script']['text'].encode()==(O/'verify_published19.py').read_bytes()
state=json.loads(files['state']['text']);sources=json.loads(files['sources']['text'])
assert state['worker_id']=='w08' and state['active_run'] is None and state['active_target'] is None
assert state['status']=='research_checkpointed_eight_catalog_steps_nineteen_helpers_sharp_quantitative_results'
assert state['native_helper_verification']['status']=='actual_completed_all_helpers_kernel_checked'
assert state['native_helper_verification']['actual_kernel_verdict_pending'] is False
ev=state['evidence'];meta=ev['verified_results_report']
assert ev['exact_proofs_merged_across_current_and_prior_owned_run']==8
assert ev['new_helper_statements_kernel_checked']==19
assert ev['successful_helper_source_and_guard_reports']==38
assert ev['parent_conjectures_solved']==0
assert meta['sha256']==expected['report'] and meta['sources_sha256']==expected['sources']
assert meta['accepted_catalog_steps']==8 and meta['successful_helper_modules']==12
assert meta['selected_helper_statements']==19 and meta['actual_clean_axiom_reports']==38
assert meta['ordinary_quantitative_notes']==7
assert sources['counts']=={'catalog_steps':8,'verified_helper_modules':12,'selected_helper_statements':19,'actual_successful_source_guard_reports':38}
assert sources['document_sha256']==expected['report']
assert len(sources['ordinary_reviewed_results'])==sources['ordinary_reviewed_note_count']==7

prior=js(O/'PUBLISHED_19_SIX_NOTE_REMOTE_READBACK.json')
prior_sources=json.loads(next(f['text'] for f in prior['files'] if f['name']=='VERIFIED_RESULTS_SOURCES.json'))
assert prior['commit']=='1f0576771df00a1b89127f271fcb6a58eeb3351d'
for field in ['accepted_catalog_steps','verified_helper_modules','actual_helper_runs','counts']:
 assert sources[field]==prior_sources[field]
assert sources['ordinary_reviewed_results'][:6]==prior_sources['ordinary_reviewed_results']

report=files['report']['text']
refs=dict(re.findall(r'^\[([^\]]+)\]: (.+)$',report,re.M))
used=set(re.findall(r'\]\[([^\]]+)\]',report))
assert used==set(refs) and len(refs)==57
resolved_note=str(PurePosixPath(files['report']['path']).parent/refs['ordinary7'])
assert resolved_note==files['final-note']['path']
row=sources['ordinary_reviewed_results'][-1]
assert row['kind']=='linear_modulus_prime_filter_refinement'
assert row['note']['repository_path']==resolved_note and row['note']['sha256']==expected['final-note']
assert row['independent_universal_review']['sha256']==expected['crt-review']
assert row['additional_independent_universal_review']['sha256']==expected['root-review']
crt=json.loads(files['crt-review']['text']);root=json.loads(files['root-review']['text'])
assert crt['status'].startswith('PASS') and root['status'].startswith('PASS')
assert crt['reviewed_note']['sha256']==root['source_sha256']==expected['final-note']
assert crt['compiler_invoked'] is False and root['compiler_invoked'] is False
for key,review_field in [('crt-review','independent_universal_review'),('root-review','additional_independent_universal_review')]:
 actual=str(PurePosixPath(resolved_note).parent/Path(row[review_field]['path']).name)
 assert actual==files[key]['path']
assert not sources['ordinary_results_counted_as_formal'] and not sources['global_endpoint_existence_claimed']
assert '\\frac{\\log\\log X}{4\\log16}' in report and '\\frac{\\log\\log X}{2\\log16}' in report

base='https://github.com/tharunekam/open-math-agents/blob/'+snapshot['commit']+'/'
result={'schema_version':1,'reviewer':'/root/github_status','reviewed_at_utc':datetime.now(timezone.utc).isoformat(),
 'status':'PASS_final_immutable_publication_state_report_ledger_and_final_note_reviews',
 'repository':'tharunekam/open-math-agents','commit':snapshot['commit'],
 'readback':info(O/'FINAL_PUBLICATION_REMOTE_READBACK.json'),'published_hashes':expected,
 'state_sha256':sha(files['state']['text'].encode()),'counts':sources['counts'],'ordinary_reviewed_notes':7,
 'active_run_null':True,'active_target_null':True,'actual_kernel_verdict_pending':False,
 'prior_published_checkpoint':prior['commit'],'all_earlier_catalog_helper_runtime_records_unchanged':True,
 'all_six_prior_ordinary_note_records_unchanged':True,
 'final_note_and_review_links_resolved':[base+files[k]['path'] for k in ['final-note','crt-review','root-review']],
 'verify_published19_script_present_and_byte_exact':True,
 'old_and_improved_cutoff_formulas_both_preserved':True,
 'runtime_audit_repeated':False,'compiler_invoked':False,'new_mathematics_added':False,
 'global_endpoint_existence_claimed':False,'github_mutations_by_reviewer':False}
p=O/'FINAL_PUBLICATION_INDEPENDENT_REVIEW.json'
p.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'commit':result['commit'],'counts':result['counts'],
 'ordinary_notes':7,'active_run':None,'compiler_verdict_pending':False,'review':info(p)},indent=2))
