"""Independently bind the fifth immutable helper batch; no compilation or dispatch."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json

B = Path('/workspace/scratch/860df6b767a1')
T = B / 'target-analysis'
C = B / 'crt-analysis/continuation-0407'
O = T / 'w08-native-batch5'

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def info(p):
    raw = p.read_bytes()
    return {'path': str(p), 'bytes': len(raw), 'sha256': sha(raw)}

def js(p):
    return json.loads(p.read_text())

def git_blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()

adapter = B / 'open-math-agents/research/math-fleet/workers/w08/helper-verifier/verify.py'
assert sha(adapter.read_bytes()) == 'b8bbfc9c6580f1dee4e75bf8044f1c204348c2073158ebcc2d8427670b3d8823'
spec = importlib.util.spec_from_file_location('binding_adapter', adapter)
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
raw = (O / 'request.json').read_bytes()
assert sha(raw) == '272ef64cb7aeda20f05e5aefff2f939e220abe5de55a8d6f698d9a7b5c84ae5d'
req = v.validate_request(raw)
key = v.verification_key(req)
assert key == '99fcc430e383a61c6ddc85e3717e10aa35d688ccef0eb595d91c3c52249f788e'
remote = js(O / 'INDEPENDENT_REMOTE_INPUTS.json')
assert remote['commit'] == '0d58ccd2a399ed11a2734015e29481699e3414c9'
assert remote['tree']['sha'] == '674b87ec75302fd41ab0b9ebe5276d61fb8df438'
assert remote['tree']['truncated'] is False
tree = {x['path']: x for x in remote['tree']['tree']}
texts = {x['path']: x['text'] for x in remote['inputs']}
assert len(texts) == 4

success_names, success_pairs, success_ids = set(), set(), set()
for n in range(1, 5):
    prior_dir = T / f'w08-native-run{n}'
    prior_req = js(prior_dir / 'evidence/request.json')
    prior_result = js(prior_dir / 'evidence/result.json')
    good = {h['id'] for h in prior_result['helpers'] if h['status'] == 'kernel_checked'}
    for item in prior_req['helpers']:
        if item['id'] in good:
            success_names.update(d['name'] for d in item['declarations'])
            success_pairs.add((item['source']['sha256'], item['guard']['sha256']))
            success_ids.add(item['id'])
assert len(success_names) == 17

expected = [
    ('AlignedPrimePowerExclusion.v2.lean', C,
     T / 'ALIGNED_PRIME_POWER_EXCLUSION_V2_EXACT_TARGET_REVIEW.json',
     '33284a40a8f191d99124f472ec28573d991c28e8f74e0c7be96b97491f865c99',
     'repair_of_rejected_prime_power_exclusion'),
    ('AlignedLargePrimeCount.v1.lean', T,
     T / 'ALIGNED_LARGE_PRIME_COUNT_V1_INDEPENDENT_REVIEW.json',
     'a628f3a3348d8a32e7fe41b3d32daac7c2544d53cf4433ff1eccfda707e87cb9',
     'new_full_window_distinct_large_prime_lower_bound')]
assert len(req['helpers']) == len(expected) == 2
results, total, selected, pairs = [], 0, set(), set()
prefix = 'research/math-fleet/workers/w08/runs/20261130T042153Z/helper-checks/batch5/'
for item, (basename, directory, review_path, assembly_sha, kind) in zip(req['helpers'], expected):
    assert Path(item['source']['path']).name == basename and len(item['declarations']) == 1
    review = js(review_path)
    assert review['status'].startswith('PASS')
    name = item['declarations'][0]['name']
    assert name not in selected and name not in success_names
    selected.add(name)
    pair = (item['source']['sha256'], item['guard']['sha256'])
    assert pair not in pairs and pair not in success_pairs
    pairs.add(pair)
    data = {}
    for role in ['source', 'guard']:
        ref = item[role]
        assert ref['commit'] == remote['commit'] and ref['path'].startswith(prefix)
        filename = Path(ref['path']).name
        entry = tree[filename]
        assert entry['type'] == 'blob' and entry['mode'] == '100644'
        content = texts[ref['path']].encode()
        assert content == (directory / filename).read_bytes()
        assert ref['sha256'] == review[role]['sha256']
        v.verify_blob(ref, content, entry['mode'], entry['sha'],
                      v.MAX_SOURCE_BYTES if role == 'source' else v.MAX_GUARD_BYTES)
        assert len(content) == entry['size']
        total += len(content)
        data[role] = content
    assembled, audit = v.assembled_bytes(item, data['source'], data['guard'])
    assert sha(assembled) == assembly_sha and audit.count(b'#print axioms') == 2
    results.append({'id': item['id'], 'kind': kind, 'source': item['source'],
                    'guard': item['guard'], 'source_bytes': len(data['source']),
                    'guard_bytes': len(data['guard']), 'mode': '100644',
                    'declarations': item['declarations'], 'assembled_sha256': sha(assembled),
                    'audit_sha256': sha(audit), 'required_actual_reports': 2,
                    'independent_source_review': info(review_path)})
assert total == 62612 and total <= v.MAX_BATCH_BYTES

workflow = js(O / 'INDEPENDENT_REMOTE_WORKFLOW.json')
wc = workflow['commit']
assert wc['sha'] == 'a3f8f8b46aa83315aa6316cb8f9f723bdf132f89'
assert [p['sha'] for p in wc['parents']] == [remote['commit']]
request_path = 'research/math-fleet/workers/w08/helper-verifier/request.json'
preflight_path = 'research/math-fleet/workers/w08/helper-verifier/SOURCE_PREFLIGHT_BATCH5.json'
files = {f['filename']: f for f in wc['files']}
assert set(files) == {request_path, preflight_path}
assert files[request_path]['sha'] == git_blob(raw)
assert workflow['request'] == req
assert files[preflight_path]['sha'] == git_blob((O / 'SOURCE_PREFLIGHT_BATCH5.json').read_bytes())
assert workflow['adapter_text'].encode() == adapter.read_bytes()
assert sha(workflow['workflow_text'].encode()) == 'e907472b9d67f1d12ee39083e6523ea784ea6e4a026a61918a991f8da819a680'

report = {
    'schema_version': 1, 'reviewer': '/root/github_status',
    'reviewed_at_utc': datetime.now(timezone.utc).isoformat(),
    'status': 'PASS_immutable_request_and_workflow_binding_actual_artifact_pending',
    'repository': 'tharunekam/open-math-agents', 'request': info(O / 'request.json'),
    'verification_key': key, 'source_commit': remote['commit'],
    'source_tree': remote['tree']['sha'], 'workflow_commit': wc['sha'],
    'workflow_parent': remote['commit'], 'changed_paths': sorted(files),
    'remote_inputs': info(O / 'INDEPENDENT_REMOTE_INPUTS.json'),
    'remote_workflow': info(O / 'INDEPENDENT_REMOTE_WORKFLOW.json'), 'adapter': info(adapter),
    'source_guard_bytes_independently_fetched': True,
    'regular_immutable_blobs_verified': True, 'deployed_adapter_and_workflow_unchanged': True,
    'helper_count': 2, 'selected_source_statements': 2, 'required_actual_axiom_reports': 4,
    'input_bytes': total, 'helpers': results,
    'deduplication': {'previous_successful_inputs_requeued': False,
        'previous_successful_selected_names_requeued': False,
        'successful_helpers_excluded': sorted(success_ids),
        'prior_distinct_successful_statements': 17,
        'both_selected_names_uncertified_before_batch': True,
        'copied_prefix_declarations_not_selected': True},
    'scope': 'Repair of the failed normalized prime-power exclusion and a new necessary lower bound of 2L distinct primes above L in a fully paid aligned window. Neither statement supplies any endpoint or proves catalog existence.',
    'source_review_authors': ['/root/exact_target', '/root/github_status'],
    'compiler_invoked': False, 'github_mutations_by_reviewer': False}
(O / 'INDEPENDENT_BINDING_REVIEW.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': report['status'], 'verification_key': key,
    'input_bytes': total, 'required_reports': 4,
    'review': info(O / 'INDEPENDENT_BINDING_REVIEW.json')}, indent=2))
