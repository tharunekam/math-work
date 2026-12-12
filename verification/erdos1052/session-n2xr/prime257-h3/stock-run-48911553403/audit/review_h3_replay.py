#!/usr/bin/env python3
"""Independently bind an accepted H3 replay to its immutable GitHub provenance."""
from pathlib import Path
import datetime, hashlib, json, re

p = Path(__file__).resolve().parent.parent
a = p / 'archive'
def read(path): return json.loads(path.read_bytes())
def digest(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def require(value, message):
    if not value: raise ValueError(message)

r = read(a/'receipt.json')
m = read(a/'candidate-manifest.json')
auth = read(p/'archive-authentication.json')
parsed = read(p/'stock-parsed.json')
run = read(p/'run-metadata.json')
jobs = read(p/'jobs-metadata.json')
worker = 'a90eaf9eb355db41393119c7538172b518f79de0'
fork = '6a6d3d1d93fc7a393fe97909566cda9f65c7c318'
tree = 'a798fd94cea1e297b361482539845abccbb7979d'
base = 'aed6d05bc9a371117f7e354194ef9cb0a144dc64'
require(auth['authentication'] == 'PASS', 'Archive not authenticated')
require(run['id'] == 48911553403 and run['head_sha'] == worker, 'Wrong worker/run')
require(run['path'] == '.github/workflows/erdos1052-prime257-n2xr.yml', 'Wrong workflow')
require(run['status'] == 'completed' and run['conclusion'] == 'success', 'Workflow not successful')
require(jobs['total_count'] == len(jobs['jobs']) == 1, 'Unexpected jobs')
j = jobs['jobs'][0]
require(j['id'] == 150427938749 and j['run_id'] == run['id'] and j['head_sha'] == worker, 'Wrong job')
require(j['status'] == 'completed' and j['conclusion'] == 'success', 'Job not successful')
require(all(s['status'] == 'completed' and s['conclusion'] == 'success' for s in j['steps']), 'Job step failed or skipped')
immutable_manifest = read(p/'audit/manifest-immutable-readback.json')
require(immutable_manifest['content'].encode() == (a/'candidate-manifest.json').read_bytes(), 'Archived manifest differs from immutable worker')
require(r['tested_commit'] == r['submission_commit'] == fork and r['tested_tree'] == tree and r['base_commit'] == base, 'Replay binding changed')
require(r['exit_code'] == 0 and r['verdict']['ok'] and r['verdict']['verdict'] == 'accepted' and r['verdict']['polarity'] == 'proof', 'Stock did not accept')
require(r['verdict']['target'] == m['expected_target'] and r['verdict']['theorem'] == 'OMA.solution', 'Wrong target')
require(r['verdict']['file'] == 'proofs/' + m['target'] + '.lean', 'Wrong proof path')
require(parsed['official_verdict'] == r['verdict'], 'Parser verdict differs')
require(parsed['bindings']['external_source_pin_verified'] and parsed['bindings']['candidate_sha256'] == m['candidate_sha256'], 'Parser source pin mismatch')
require(parsed['summary']['unparsed_record_count'] == 0 and parsed['summary']['severity_counts'].get('error', 0) == 0, 'Error or unparsed diagnostics')
obs = parsed['audit_observations']
require(len(obs['position_bound_guard_indices']) == 1 and len(obs['position_bound_nonce_indices']) == 1, 'Ambiguous guard or nonce')
require(obs['position_bound_axiom_report_index'] is not None and obs['report_shape'] == 'axiom_list', 'No position-bound axiom report')
require(obs['reported_axioms'] == ['Classical.choice', 'Quot.sound', 'propext'] and not obs['reported_axioms_outside_stock_allowlist'], 'Unexpected axioms')
require(parsed['trace_metadata']['lean_exit_code'] == parsed['trace_metadata']['checker_exit_code'] == 0, 'Trace exit failed')
require(parsed['trace_metadata']['stock_axiom_scan_result'] == 'OK', 'Stock axiom scan not OK')
require(parsed['trace_metadata']['guard_command'] == '#oma_guard proof OMA.solution ' + m['expected_target'], 'Wrong signature guard')
trusted = read(a/'after-trusted-inputs.json')
canonical = read(p/'audit/canonical-trees-readback.json')
tool_blobs = {'tools/' + e['path']: e['sha'] for e in canonical['tools']['tree'] if e['type'] == 'blob'}
tool_blobs['data/catalog.json'] = next(e['sha'] for e in canonical['data']['tree'] if e['path'] == 'catalog.json')
require(all(x['git_blob'] == tool_blobs[n] for n, x in trusted.items()), 'Trusted inputs not canonical')
require(read(a/'before-trusted-inputs.json') == trusted == r['trusted_inputs'], 'Trusted inputs changed')
for name, expected_sha, expected_blob in [
    ('workflow','8b38c2c25ab3d8de33cd83c40dcfaba19b1c9bb0378e4cb61645332cae59b831','54e73fcf365b6bec6b742355ea1a6d3bfe26d078'),
    ('driver','f33ddbe98edf6aa2da3e4dd260b7f07bea90943a3f043974efffef534486639d','c028af2eafaa208f9745221ed1fdf8073aa0e196')]:
    x = read(p/('audit/' + name + '-immutable-readback.json'))
    require(x['sha'] == expected_blob and hashlib.sha256(x['content'].encode()).hexdigest() == expected_sha, 'Unreviewed ' + name)
    require(hashlib.sha1(b'blob ' + str(len(x['content'].encode())).encode() + b'\0' + x['content'].encode()).hexdigest() == expected_blob, 'Git blob mismatch: ' + name)
log = (p/'job.log').read_text()
normalized = '\n'.join(re.sub(r'^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d+Z ?', '', line) for line in log.splitlines())
start = 'BEGIN_E1052_N2XR_STOCK_RECEIPT'
end = 'END_E1052_N2XR_STOCK_RECEIPT'
require(normalized.count(start) == normalized.count(end) == 1, 'Ambiguous raw job-log receipt')
raw_receipt = json.loads(normalized.split(start,1)[1].split(end,1)[0])
require(raw_receipt == r, 'Raw job-log receipt differs from archive')
require((a/'submission.lean').read_bytes() == (p.parent/'stock-run-48907726964/archive/submission.lean').read_bytes(), 'Source differs from initial acceptance')
commands = r['commands']
require(all(c['exit_code'] == 0 for c in commands), 'Nonzero command exit')
stock = [c for c in commands if c['name'].startswith('stock-check')][-1]
severity = parsed['summary']['severity_counts']
review = {
 'session_id': m['session_id'], 'reviewer': 'h3_replay_auth',
 'reviewed_at_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'verdict': 'PASS_AUTHENTICATED_STOCK_ACCEPTANCE', 'verification_mode':'submission_replay',
 'run_id':run['id'], 'job_id':j['id'], 'run_url':run['html_url'],
 'worker_head':worker, 'base_commit':base, 'tested_commit':fork, 'tested_tree':tree,
 'artifact_id':auth['artifact_id'], 'zip_sha256':auth['zip_sha256'], 'zip_bytes':auth['zip_bytes'],
 'indexed_members':auth['indexed_members'], 'zip_regular_members':auth['zip_regular_members'],
 'all_indexed_members_valid':True, 'source_sha256':r['source_sha256'], 'source_bytes':r['source_bytes'],
 'proof_blob':r['proof_blob'], 'exact_target':m['expected_target'], 'expected_import_git_blob':m['expected_import_git_blob'],
 'official_exit_code':r['exit_code'], 'official_verdict':r['verdict']['verdict'], 'official_reason':r['verdict']['reason'],
 'stock_command':stock['command'], 'stock_seconds':stock['seconds'], 'all_commands_exit_zero':True,
 'canonical_prebuild_retry_used':any(c['name']=='canonical-prebuild' for c in commands),
 'lean_version':r['lean_version'].strip(), 'formal_commit':r['formal_commit'], 'mathlib_commit':r['mathlib_commit'],
 'raw_job_log_receipt_equals_archive_receipt':True, 'raw_job_log_sha256':digest(p/'job.log'),
 'source_equals_initial_accepted_source':True, 'archived_manifest_equals_immutable_worker_manifest':True,
 'worker_workflow_and_driver_bound_by_immutable_connector_readback':True,
 'trusted_inputs_bound_to_direct_canonical_git_tree_readback':True,
 'actual_fork_bound_before_and_after':True, 'submission_binding':r['submission_binding'],
 'diagnostic_count':parsed['summary']['message_count'], 'errors':severity.get('error',0),
 'warnings':severity.get('warning',0), 'information':severity.get('information',0),
 'audit':obs, 'trace_metadata':parsed['trace_metadata'],
 'warnings_detail':[x for x in parsed['records'] if x.get('message',{}).get('severity')=='warning'],
 'scope':['This authenticates the actual fork commit and its sole canonical parent; no synthetic staging commit is substituted.',
          'The immutable workflow checks an exact one-file regular proof addition, unchanged canonical tools/catalog and before/after source identities.',
          'No PR, merge, or leaderboard credit is claimed by this review.',
          'No remote repository, shared ledger, candidate source, manifest, or workflow was modified by this review.']
}
(p/'independent-review.json').write_text(json.dumps(review,indent=2)+'\n')
rows=[]
for f in sorted(p.rglob('*')):
    if f.is_file() and f.name != 'REVIEW_SHA256SUMS.json':
        rows.append({'path':f.relative_to(p).as_posix(),'bytes':f.stat().st_size,'sha256':digest(f)})
(p/'REVIEW_SHA256SUMS.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps({k:review[k] for k in ['verdict','run_id','tested_commit','tested_tree','official_exit_code','official_verdict','stock_seconds','zip_sha256','zip_bytes','errors','warnings']},indent=2))
