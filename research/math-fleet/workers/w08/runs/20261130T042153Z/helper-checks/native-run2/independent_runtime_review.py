"""Independent validation of complete run 2 evidence; never invokes Lean."""
from pathlib import Path, PurePosixPath
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import re
import zipfile

BASE = Path('/workspace/scratch/860df6b767a1')
OUT = BASE / 'target-analysis/w08-native-run2'
EV = OUT / 'evidence'
REPO = BASE / 'open-math-agents'
def sha(raw): return hashlib.sha256(raw).hexdigest()
def blob(raw): return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
def js(path): return json.loads(path.read_text())
def info(path):
    raw = path.read_bytes()
    return {'path': str(path), 'bytes': len(raw), 'sha256': sha(raw)}

remote = js(OUT / 'INDEPENDENT_REMOTE_METADATA.json')
prior = js(BASE / 'target-analysis/w08-native-next/INDEPENDENT_BINDING_REVIEW.json')
infra = js(BASE / 'target-analysis/w08-native-prepare/INDEPENDENT_REVIEW.json')
run = remote['run']
assert run['id'] == 46363480058
assert run['head_sha'] == '308930d4995805361884a3a945dc692464c73b20'
assert run['status'] == 'completed' and run['conclusion'] == 'failure'
assert run['event'] == 'push' and run['head_branch'] == 'research/math-fleet/w08'
assert run['run_attempt'] == 1
assert remote['artifacts']['total_count'] == 1
artifact = remote['artifacts']['artifacts'][0]
assert artifact['id'] == 15351730576
assert artifact['workflow_run']['head_sha'] == run['head_sha']
raw_archive = (OUT / 'artifact.zip').read_bytes()
assert len(raw_archive) == artifact['size_in_bytes'] == 47720
assert sha(raw_archive) == 'f155ab2f4e2fbce2162b73cc9ef11dd95321241cbad2fec571f09ca34bbc5fca'
assert artifact['digest'] == 'sha256:' + sha(raw_archive)
assert artifact['expired'] is False

archive = zipfile.ZipFile(OUT / 'artifact.zip')
entries = archive.infolist()
assert len(entries) == 30 and len({x.filename for x in entries}) == 30
for entry in entries:
    name = entry.filename
    path = PurePosixPath(name)
    assert not path.is_absolute() and str(path) == name
    assert '..' not in path.parts and not entry.is_dir()
    assert ((entry.external_attr >> 16) & 0o170000) != 0o120000
    assert archive.read(name) == (EV / name).read_bytes()
manifest = {}
for line in (EV / 'SHA256SUMS').read_text().splitlines():
    digest, name = line.split('  ', 1)
    assert re.fullmatch('[0-9a-f]{64}', digest) and name not in manifest
    assert sha((EV / name).read_bytes()) == digest
    manifest[name] = digest
assert len(manifest) == 29
assert set(manifest) == set(archive.namelist()) - {'SHA256SUMS'}
assert {str(p.relative_to(EV)) for p in EV.rglob('*') if p.is_file()} == set(archive.namelist())

request_raw = (EV / 'request.json').read_bytes()
assert request_raw == (BASE / 'target-analysis/w08-native-next/request.json').read_bytes()
assert sha(request_raw) == prior['request']['sha256']
adapter = REPO / 'research/math-fleet/workers/w08/helper-verifier/verify.py'
assert sha(adapter.read_bytes()) == prior['adapter']['sha256'] == infra['adapter']['sha256']
spec = importlib.util.spec_from_file_location('reviewed_adapter', adapter)
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
request = v.validate_request(request_raw)
validation = js(EV / 'validation.json')
provenance = js(EV / 'provenance.json')
result = js(EV / 'result.json')
before = js(EV / 'environment.json')
after = js(EV / 'environment-after.json')
assert before == after and before['pins'] == provenance['pins'] == v.PINS
assert (EV / 'environment.json').read_bytes() == (EV / 'environment-after.json').read_bytes()
assert before['packages']['mathlib'] == v.PINS['mathlib_commit']
assert v.PINS['lean_commit'] in before['versions']['lean']
assert 'version 4.33.1,' in before['versions']['lean']
assert before['fc_manifest_sha256'] == 'c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9'
assert before == js(BASE / 'target-analysis/w08-native-run1/evidence/environment.json')
assert validation['status'] == 'validated'
for rec in [validation, result]:
    assert rec['run_id'] == str(run['id']) and rec['run_attempt'] == '1'
    assert rec['workflow_commit'] == run['head_sha']
    assert rec['verification_key'] == prior['verification_key']
assert v.verification_key(request) == provenance['verification_key'] == prior['verification_key']
assert validation['request_sha256'] == sha(request_raw)
assert provenance['adapter_sha256'] == prior['adapter']['sha256']
assert provenance['workflow_sha256'] == infra['workflow']['sha256']
assert result['status'] == 'rejected'
assert not result['official_checked'] and not result['catalog_acceptance']
assert not result['new_mathematical_result_claimed']

commit = remote['commit']
assert commit['sha'] == run['head_sha'] and len(commit['parents']) == 1
assert commit['parents'][0]['sha'] == prior['source_commit']
remote_files = {x['filename']: x for x in commit['files']}
assert set(remote_files) == set(validation['changed_paths']) == {
    v.PREFIX + 'request.json', v.PREFIX + 'SOURCE_PREFLIGHT_BATCH2.json'}
assert remote_files[v.REQUEST_PATH]['sha'] == blob(request_raw)

inputs = {x['id']: x for x in prior['helpers']}
outcomes = {x['id']: x for x in result['helpers']}
bindings, checked = [], []
runner = '/home/runner/work/open-math-agents/open-math-agents'
pattern = re.compile(r"'([^'\n]+)' depends on axioms: \[([^\]]*)\]")
for item in request['helpers']:
    directory = EV / item['id']
    source = (directory / 'source.lean').read_bytes()
    guard = (directory / 'guard.lean').read_bytes()
    old = inputs[item['id']]
    for role, raw in [('source', source), ('guard', guard)]:
        ref = item[role]
        assert ref == old[role]
        v.verify_blob(ref, raw, old['mode'], old[role]['git_blob'],
                      v.MAX_SOURCE_BYTES if role == 'source' else v.MAX_GUARD_BYTES)
    assembled, audit = v.assembled_bytes(item, source, guard)
    assert assembled == (directory / 'assembled.lean').read_bytes()
    assert audit == (directory / 'audit.lean').read_bytes()
    assert sha(assembled) == old['assembled_sha256'] == outcomes[item['id']]['assembled_sha256']
    bindings.append(v.input_entry(item, assembled))
    invocation = js(directory / 'invocation.json')
    assert invocation['argv'] == [runner + '/.elan/bin/lake', 'env', 'lean',
                                  runner + '/helper-evidence/' + item['id'] + '/assembled.lean']
    assert invocation['cwd'] == runner + '/fc'
    assert invocation['timeout_seconds'] == 600 and invocation['timed_out'] is False
    log = (directory / 'compile.log').read_text()
    names = [d[k] for d in item['declarations'] for k in ['name', 'guard_name']]
    actual = {}
    for match in pattern.finditer(log):
        assert match[1] not in actual
        actual[match[1]] = {
            'axioms': sorted(s.strip() for s in match[2].split(',') if s.strip()),
            'actual_report': match[0]}
    assert set(actual) == set(names)
    if item['id'] == 'erdos396-aligned-local-family':
        assert invocation['exit_code'] == 1 and outcomes[item['id']]['status'] == 'rejected'
        assert all('sorryAx' in x['axioms'] for x in actual.values())
        assert ':206:2: error: maximum recursion depth has been reached' in log
        assert ':295:4: error: No goals to be solved' in log
        assert not (directory / 'axioms.json').exists()
        status = 'rejected_not_kernel_checked'
    else:
        assert invocation['exit_code'] == 0 and outcomes[item['id']]['status'] == 'kernel_checked'
        assert ': error:' not in log and 'sorryAx' not in log
        warnings = re.findall(r':(\d+):(\d+): warning: ([^\n]*)', log)
        expected_warnings = {
            'erdos396-mersenne-alignment-repair': [
                ('291', '24', 'This simp argument is unused:'),
                ('299', '24', 'This simp argument is unused:')],
            'erdos396-balanced-semiprime-window': [
                ('334', '48', 'This simp argument is unused:'),
                ('334', '53', 'This simp argument is unused:'),
                ('338', '30', 'Variable name `hL` is not explicitly referenced.')]}
        assert warnings == expected_warnings[item['id']]
        assert all(set(x['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}
                   for x in actual.values())
        assert actual == outcomes[item['id']]['axioms'] == js(directory / 'axioms.json')
        status = 'independently_confirmed_kernel_checked'
    checked.append({
        'id': item['id'], 'status': status, 'selected_source_statements': len(item['declarations']),
        'declarations': item['declarations'], 'source': item['source'], 'guard': item['guard'],
        'assembled_sha256': sha(assembled), 'compiler_exit_code': invocation['exit_code'],
        'timed_out': False, 'actual_axiom_reports': actual,
        'compile_log': info(directory / 'compile.log'), 'invocation': info(directory / 'invocation.json'),
        'nonfatal_diagnostics': re.findall(r':(\d+):(\d+): warning: ([^\n]*)', log)})
v.verify_provenance(request_raw, validation, provenance, bindings)
good = [x for x in checked if x['status'] == 'independently_confirmed_kernel_checked']
assert len(good) == 2 and sum(x['selected_source_statements'] for x in good) == 2
assert sum(len(x['actual_axiom_reports']) for x in good) == 4
run1 = js(BASE / 'target-analysis/w08-native-run1/INDEPENDENT_RUNTIME_REVIEW.json')
old_names = {d['name'] for h in run1['helpers'] if h['status'] == 'independently_confirmed_kernel_checked'
             for d in h['declarations']}
new_names = {d['name'] for h in good for d in h['declarations']}
assert old_names.isdisjoint(new_names) and len(old_names | new_names) == 12
job_log = (OUT / 'job.log').read_text()
assert 'SHA256 digest of uploaded artifact zip is ' + sha(raw_archive) in job_log
assert 'Artifact ID 15351730576' in job_log

review = {
    'schema_version': 1, 'reviewer': '/root/github_status',
    'reviewed_at_utc': datetime.now(timezone.utc).isoformat(),
    'status': 'PASS_evidence_integrity_two_individually_kernel_checked_helpers_one_rejected_helper',
    'repository': 'tharunekam/open-math-agents', 'run': run, 'artifact': artifact,
    'archive': info(OUT / 'artifact.zip'), 'archive_entries': 30, 'manifest_verified_files': 29,
    'job_log': info(OUT / 'job.log'), 'remote_metadata': info(OUT / 'INDEPENDENT_REMOTE_METADATA.json'),
    'binding_review': info(BASE / 'target-analysis/w08-native-next/INDEPENDENT_BINDING_REVIEW.json'),
    'infrastructure_review': info(BASE / 'target-analysis/w08-native-prepare/INDEPENDENT_REVIEW.json'),
    'runtime_before_after_identical': True, 'runtime_identical_to_run1': True, 'runtime': before,
    'request_sha256': sha(request_raw), 'verification_key': prior['verification_key'],
    'adapter_sha256': provenance['adapter_sha256'], 'workflow_sha256': provenance['workflow_sha256'],
    'helpers': checked, 'confirmed_successful_helpers': 2,
    'confirmed_new_selected_source_statements': 2, 'confirmed_new_actual_axiom_reports': 4,
    'cumulative_distinct_selected_source_statements_runs1_and2': 12,
    'cumulative_successful_actual_axiom_reports_runs1_and2': 24,
    'aggregate_job_conclusion': 'failure', 'aggregate_adapter_status': 'rejected',
    'failure_scope': 'Only the arbitrary-height local family v2 failed: recursion depth at coefficient_pos and a redundant tactic after rw had closed a goal. Both selected source/guard reports contain sorryAx, so it is not certified.',
    'success_scope': 'Exact reduced-factorial alignment obstruction and the conditional balanced-semiprime whole-window divisibility criterion are kernel checked. Their copied dependencies are transitively audited, not separately counted as new selected statements.',
    'next_step': 'Repair and compile only the rejected family plus genuinely new reviewed inputs; do not requeue successful alignment or balanced-window inputs.',
    'official_catalog_acceptance': False, 'global_endpoint_existence_proved': False,
    'reviewer_invoked_compiler': False, 'actual_compiler_evidence_verified': True,
    'github_mutations_by_reviewer': False}
(OUT / 'INDEPENDENT_RUNTIME_REVIEW.json').write_text(json.dumps(review, indent=2) + '\n')
print(json.dumps({'status': review['status'], 'successful_helpers': 2,
                  'selected_source_statements': 2, 'actual_axiom_reports': 4,
                  'review': info(OUT / 'INDEPENDENT_RUNTIME_REVIEW.json')}, indent=2))
