"""Independent offline relocation and immutable-input checks. Never invokes Lean."""
import hashlib
import importlib.util
import json
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

BASE = Path('/workspace/scratch/860df6b767a1')
REPO = BASE / 'open-math-agents'
OUT = BASE / 'target-analysis/w08-native-prepare'
PREFIX = REPO / 'research/math-fleet/workers/w08/helper-verifier'
WF = REPO / '.github/workflows/math-fleet-w08-helper.yml'
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
def info(path):
    raw = path.read_bytes()
    return {'path': str(path), 'bytes': len(raw), 'sha256': sha(raw), 'git_blob': blob(raw)}
def js(path):
    return json.loads(path.read_text())

remote = js(OUT / 'INDEPENDENT_REMOTE_METADATA.json')
final_remote = js(OUT / 'INDEPENDENT_FINAL_REMOTE_SNAPSHOT.json')
assert remote['original_run']['conclusion'] == 'success'
assert remote['original_run']['head_sha'] == 'bbd03cf51dffbae70b761c0cd3d89c4d61adaf8c'
assert all(x['state'] == 'closed' and not x['merged'] for x in final_remote['queue_prs'])
original_entries = {x['name']: x for x in remote['original_directory']}
old = (OUT / 'w02-reference-verify.py').read_bytes()
new = (PREFIX / 'verify.py').read_bytes()
expected = old.replace(b'refs/heads/research/math-fleet/w02', b'refs/heads/research/math-fleet/w08').replace(b'research/math-fleet/workers/w02/color-cover-verifier/', b'research/math-fleet/workers/w08/helper-verifier/').replace(b'.github/workflows/math-fleet-w02-color-cover.yml', b'.github/workflows/math-fleet-w08-helper.yml')
assert new == expected
assert blob(old) == original_entries['verify.py']['sha']
old_tests = (OUT / 'w02-reference-test_verify.py').read_bytes()
new_tests = (PREFIX / 'test_verify.py').read_bytes()
assert new_tests == old_tests.replace(b'group: math-fleet-w02-verify', b'group: math-fleet-verify')
assert blob(old_tests) == original_entries['test_verify.py']['sha']
old_workflow = (OUT / 'w02-reference-workflow.yml').read_text()
assert old_workflow == final_remote['original_workflow_contents']
new_workflow = WF.read_text()
expected_workflow = old_workflow.replace('math-fleet-w02-color-cover', 'math-fleet-w08-helper').replace('Color-cover helper verification', 'W08 reviewed Erdős396 helper verification').replace('research/math-fleet/w02', 'research/math-fleet/w08').replace('research/math-fleet/workers/w02/color-cover-verifier', 'research/math-fleet/workers/w08/helper-verifier').replace('# Share the existing w02 verification lane; helpers do not add a second w02 lane.', '# Keep the existing shared verification lane and do not cancel another run.').replace('group: math-fleet-w02-verify', 'group: math-fleet-verify')
assert new_workflow == expected_workflow
assert blob((PREFIX / 'runtime-pin-evidence.json').read_bytes()) == original_entries['runtime-pin-evidence.json']['sha']

spec = importlib.util.spec_from_file_location('independent_w08_verifier', PREFIX / 'verify.py')
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
request_raw = (PREFIX / 'request.json').read_bytes()
request = v.validate_request(request_raw)
pr12 = js(OUT / 'PR12_IMMUTABLE_REQUEST.json')
pr18 = js(OUT / 'PR18_IMMUTABLE_REQUEST.json')
assert request['helpers'] == pr12['helpers'] + pr18['helpers']
assert sha(request_raw) == '9a992a15ea4ca236db1a6289a57761d03052052045f14516a0ad9c88722248ea'
assert v.verification_key(request) == 'b1981f3328541aff628aae673696776840a5e5c4eab273af638a6bf6e41673be'
prior_metadata = js(BASE / 'target-analysis/w08-helper-queue/REMOTE_INPUT_METADATA.json')
trees = {x['source_commit']: {y['path']: y for y in x['entries']} for x in prior_metadata['directories']}
trees['6dc32fa161aebb36a63516d5cfc67edc4019b15f'] = {x['path']: x for x in remote['aligned_tree']['tree']}
preflight = js(PREFIX / 'SOURCE_PREFLIGHT.json')
expected_assembly = {x['id']: x for x in preflight['helpers']}
results = []
total = 0
for helper in request['helpers']:
    local = {}
    bindings = {}
    for role in ['source', 'guard']:
        ref = helper[role]
        path = REPO / ref['path']
        raw = path.read_bytes()
        entry = trees[ref['commit']][Path(ref['path']).name]
        v.verify_blob(ref, raw, entry['mode'], entry['sha'], v.MAX_SOURCE_BYTES if role == 'source' else v.MAX_GUARD_BYTES)
        assert entry['size'] == len(raw)
        local[role] = raw
        bindings[role] = {**ref, 'mode': entry['mode'], 'bytes': len(raw)}
        total += len(raw)
    assembled, audit = v.assembled_bytes(helper, local['source'], local['guard'])
    assert sha(assembled) == expected_assembly[helper['id']]['assembled_sha256']
    assert sha(audit) == expected_assembly[helper['id']]['audit_sha256']
    names = [d[k] for d in helper['declarations'] for k in ['name', 'guard_name']]
    assert len(names) == len(set(names))
    results.append({'id': helper['id'], **bindings, 'declarations': helper['declarations'], 'assembled_sha256': sha(assembled), 'audit_sha256': sha(audit), 'required_actual_axiom_reports': len(names)})
assert total == 35780 and total <= v.MAX_BATCH_BYTES
assert sum(len(x['declarations']) for x in results) == 11
assert sum(x['required_actual_axiom_reports'] for x in results) == 22
assert len({(x['source']['sha256'], x['guard']['sha256']) for x in results}) == 4

test_cmd = [sys.executable, '-I', '-B', '-m', 'unittest', 'discover', '-s', 'research/math-fleet/workers/w08/helper-verifier', '-p', 'test_verify.py', '-v']
test_run = subprocess.run(test_cmd, cwd=REPO, capture_output=True, text=True, timeout=60)
log = test_run.stdout + test_run.stderr
(OUT / 'INDEPENDENT_TEST_LOG.txt').write_text(log)
assert test_run.returncode == 0 and 'Ran 28 tests' in log and log.rstrip().endswith('OK')

report = {
 'schema_version': 1,
 'reviewer': '/root/github_status',
 'reviewed_at_utc': datetime.now(timezone.utc).isoformat(),
 'status': 'PASS_independent_source_infrastructure_and_offline_validation_only',
 'repository': 'tharunekam/open-math-agents',
 'source_baseline': remote['original_run'],
 'adapter': info(PREFIX / 'verify.py'),
 'tests': info(PREFIX / 'test_verify.py'),
 'workflow': info(WF),
 'request': info(PREFIX / 'request.json'),
 'runtime_pin_evidence': info(PREFIX / 'runtime-pin-evidence.json'),
 'verification_key': v.verification_key(request),
 'exact_relocation': {
  'adapter': 'Only BRANCH, PREFIX, and WORKFLOW_PATH identifiers changed; byte-for-byte equality after these substitutions.',
  'tests': 'Only expected shared concurrency group changed; no test removed or weakened.',
  'workflow': 'Only names, owner paths, explanatory concurrency comment and shared concurrency group changed; executable bodies otherwise identical.',
  'runtime_evidence': 'Unchanged Git blob f5b2cec2f3a04393ff785e43eaa08f724849ee2a.'
 },
 'independent_test_run': {'command': test_cmd, 'cwd': str(REPO), 'exit_code': test_run.returncode, 'tests_run': 28, 'log': info(OUT / 'INDEPENDENT_TEST_LOG.txt'), 'lean_invoked': False},
 'queue_deduplication': {'exact_union_of': [12, 18], 'helper_objects_identical_to_immutable_prior_requests': True, 'live_pr_observations': final_remote['queue_prs'], 'distinct_helpers': 4, 'selected_source_declarations': 11, 'required_actual_axiom_reports': 22, 'input_bytes': total, 'excluded': ['ProgressionObstruction, retained by w06', 'Previously checked BoundaryCarry declarations as new selections', 'Standalone alignment dependencies copied into the composed selected theorem']},
 'helpers': results,
 'reviewed_boundaries': [
  'Only push events for the selected repository and owned w08 ref; actual HEAD, event after and environment SHA must agree.',
  'Exactly one nonmerge, nonforced, nondeleted push commit; event before must equal its sole parent.',
  'All changed paths restricted to the w08 helper-verifier prefix or its named workflow. Official checker, another worker and global request are not writable through this workflow.',
  'Strict finite schema; immutable source and guard commit/blob/SHA; regular 100644 files; canonical worker paths; byte limits and duplicate pair rejection.',
  'Mathlib-only imports, no unsafe/native_decide/sorry/axiom/elaboration commands; separate named root-qualified guards; generated audits for both selected source and guard declarations.',
  'Pinned actual Lean version and compiler commit, exact host and Mathlib commits, all dependency revisions, clean tracked files, before/after environment identity.',
  'Full actual compiler exit status and timeout evidence; exactly the required complete axiom reports, permitting only propext, Classical.choice, Quot.sound; faults and rejected proofs cannot pass.',
  'contents:read, no persisted Git credentials, trusted exact cache restore only and no cache save, shared math-fleet-verify queue with cancellation disabled.',
  'No helper is labeled an official catalog solution; no mathematical acceptance or kernel check is inferred from these offline tests.'
 ],
 'dispatch_requirements': ['Parent retains current w08 ownership and publishes exactly one permitted-path commit.', 'Actual Actions run must bind the reviewed request and executable hashes.', 'Download and verify actual evidence, all source/guard/assembly hashes, runtime identities, compiler returns and 22 complete allowed-axiom reports before claiming kernel_checked.'],
 'known_limitations': ['The conservative lexical source policy is not a hostile-code sandbox; selected inputs were separately reviewed.', 'Current local tests exercise infrastructure with fixtures; no local Lean runtime was available.', 'No new workflow commit, run ID or compiler result is invented or claimed.'],
 'compiler_invoked': False,
 'github_mutations_by_reviewer': False,
 'review_evidence': [info(OUT / 'INDEPENDENT_REMOTE_METADATA.json'), info(OUT / 'INDEPENDENT_FINAL_REMOTE_SNAPSHOT.json'), info(OUT / 'PR12_IMMUTABLE_REQUEST.json'), info(OUT / 'PR18_IMMUTABLE_REQUEST.json')]
}
(OUT / 'INDEPENDENT_REVIEW.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': report['status'], 'tests': 28, 'inputs': total, 'helpers': 4, 'selected': 11, 'axiom_reports_required': 22, 'report': info(OUT / 'INDEPENDENT_REVIEW.json'), 'test_log': info(OUT / 'INDEPENDENT_TEST_LOG.txt')}, indent=2))
