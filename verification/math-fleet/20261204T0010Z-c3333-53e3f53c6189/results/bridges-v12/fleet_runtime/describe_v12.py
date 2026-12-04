"""Produce a human and machine handoff using only an actually verified run."""
import json,sys,pathlib
from pathlib import Path
run=int(sys.argv[1])
p=Path('bridge-observations')/str(run)
def data(f):return json.loads((p/f).read_bytes())
a=data('artifact-integrity.json');r=data('recovered/receipt-readback.json');q=data('recovered/research-helper-receipt.json')
req=json.loads(Path('hosted-lean-bridges-v12/helper-request.json').read_bytes())
assert a['integrity_passed'] and a['run_id']==r['run_id']==run and r['commit']==a['commit']==q['evidence_commit']
assert r['receipt_sha256']==a['raw_receipt_sha256'] and a['raw_receipt_bytes']==r['receipt_bytes'] and a['exact_console_receipt_matches_artifact']
assert r['passed']==a['hosted_helper_check_passed']==q['helper_check_passed']
compiled=q['compile_ledger']['modules']
good=[m['module'] for m in compiled if m['kernel_compile_success']]
s=dict(kind='actual_conditional_pattern_bridge_result',run_url=r['run_url'],job_url=r['job_url'],source_commit=r['commit'],passed=r['passed'],modules_required=18,modules_passed=len(good),reports_required=191,reports_observed=r['axiom_reports'],passing_receipt_gates=sum(r['gates'].values()),receipt_gates=len(r['gates']),failed_receipt_gates=r['failed_gates'],**{k:a[k] for k in ['artifact_id','zip_bytes','zip_sha256','raw_receipt_bytes','raw_receipt_sha256','integrity_passed','audit_scope','failed_modules','skipped_modules']},final_module={k:compiled[-1].get(k) for k in ('module','elapsed_seconds','exit_code','kernel_compile_success','source_sha256','olean_sha256')},final_declarations=req['modules'][-1]['declarations'],scope='Physical packing in the 35 by 35 case with quadrant counts (3,3,3,3), given membership of its NW holes in the saved catalog. The helper does not supply that membership for arbitrary packings or a full assignment for the saved CNF.',official_checked=False,full_root_accepted=False,publication_ready=False)
if r['passed']:
 assert (len(good),r['axiom_reports'],len(r['gates']),all(r['gates'].values()))==(18,191,23,True)
 assert not a['failed_modules'] and not a['skipped_modules'] and len(s['final_declarations'])==8
 assert all(k in q['axioms'] for k in s['final_declarations'])
Path('BRIDGE-V12-RESULT-ANALYSIS.json').write_text(json.dumps(s,indent=2)+'\n')
print(json.dumps({k:s[k] for k in ['passed','modules_passed','reports_observed','raw_receipt_sha256','zip_sha256','zip_bytes','artifact_id','final_module']}))
