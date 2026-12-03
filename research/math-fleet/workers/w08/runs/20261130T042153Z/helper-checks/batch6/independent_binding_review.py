"""Independently bind the sixth immutable helper batch; no compilation or dispatch."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json

B = Path('/workspace/scratch/860df6b767a1')
T = B / 'target-analysis'
C = B / 'crt-analysis/continuation-0407'
O = T / 'w08-native-batch6'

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
assert sha(raw) == '09a00274526ff00d0cfc0e79d10657cfe9e25142f1664910d0a8c532af07ca80'
req = v.validate_request(raw)
key = v.verification_key(req)
assert key == 'a6ff32db6152eac7ff53c982b7c94299c8d81658c0498516d149f74a8c62ebff'
remote = js(O / 'INDEPENDENT_REMOTE_INPUTS.json')
assert remote['commit'] == 'e16e2cd048c982484b69e447a5ffc81beffb38c9'
assert remote['tree']['sha'] == 'df55d71a73f6a2845cddb153bd791d7119ba8154'
assert remote['tree']['truncated'] is False
tree = {x['path']: x for x in remote['tree']['tree']}
texts = {x['path']: x['text'] for x in remote['inputs']}
assert len(texts) == 4

success_names, success_pairs, success_ids = set(), set(), set()
for n in range(1, 6):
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
    ('AlignedPrimePowerExclusion.v3.lean', C,
     T / 'PP_V3_COUNT_V2_INDEPENDENT_REVIEW.json',
     'c20c73108dc2aaac344fe038e8ec408edf29a3815937d17387d54e1e93e6af4d',
     'repair_of_rejected_prime_power_exclusion'),
    ('AlignedLargePrimeCount.v2.lean', T,
     T / 'PP_V3_COUNT_V2_INDEPENDENT_REVIEW.json',
     'f16d20fe51148c37a9ce2e6391cc9be974a0f716d1fb3df8fc0344f8719d09a5',
     'shared_dependency_repair_for_unverified_distinct_prime_bound')]
assert len(req['helpers']) == len(expected) == 2
results, total, selected, pairs = [], 0, set(), set()
prefix = 'research/math-fleet/workers/w08/runs/20261130T042153Z/helper-checks/batch6/'
for item, (basename, directory, review_path, assembly_sha, kind) in zip(req['helpers'], expected):
    assert Path(item['source']['path']).name == basename and len(item['declarations']) == 1
    review = js(review_path)
    assert review['status'].startswith('PASS')
    reviewed_input = next(x for x in review['sources'] if Path(x['source']['path']).name == basename)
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
        assert ref['sha256'] == reviewed_input[role]['sha256']
        v.verify_blob(ref, content, entry['mode'], entry['sha'],
                      v.MAX_SOURCE_BYTES if role == 'source' else v.MAX_GUARD_BYTES)
        assert len(content) == entry['size']
        total += len(content)
        data[role] = content
    assembled, audit = v.assembled_bytes(item, data['source'], data['guard'])
    assert sha(assembled) == assembly_sha == reviewed_input['assembled_sha256'] and audit.count(b'#print axioms') == 2
    results.append({'id': item['id'], 'kind': kind, 'source': item['source'],
                    'guard': item['guard'], 'source_bytes': len(data['source']),
                    'guard_bytes': len(data['guard']), 'mode': '100644',
                    'declarations': item['declarations'], 'assembled_sha256': sha(assembled),
                    'audit_sha256': sha(audit), 'required_actual_reports': 2,
                    'independent_source_review': info(review_path)})
assert total == 62752 and total <= v.MAX_BATCH_BYTES

workflow = js(O / 'INDEPENDENT_REMOTE_WORKFLOW.json')
wc = workflow['commit']
assert wc['sha'] == 'f06703b21ba25e13b126e8035b0952702e8f8d71'
assert [p['sha'] for p in wc['parents']] == [remote['commit']]
request_path = 'research/math-fleet/workers/w08/helper-verifier/request.json'
preflight_path = 'research/math-fleet/workers/w08/helper-verifier/SOURCE_PREFLIGHT_BATCH6.json'
files = {f['filename']: f for f in wc['files']}
assert set(files) == {request_path, preflight_path}
assert files[request_path]['sha'] == git_blob(raw)
assert workflow['request'] == req
assert files[preflight_path]['sha'] == git_blob((O / 'SOURCE_PREFLIGHT_BATCH6.json').read_bytes())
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
    'source_review_authors': ['/root/github_status'],
    'compiler_invoked': False, 'github_mutations_by_reviewer': False}
(O / 'INDEPENDENT_BINDING_REVIEW.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': report['status'], 'verification_key': key,
    'input_bytes': total, 'required_reports': 4,
    'review': info(O / 'INDEPENDENT_BINDING_REVIEW.json')}, indent=2))
