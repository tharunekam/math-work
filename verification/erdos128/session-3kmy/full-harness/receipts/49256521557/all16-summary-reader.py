"""Aggregate independently authenticated worker evidence; never accept the final join."""
import hashlib
import json
from pathlib import Path

BASE = Path(__file__).resolve().parent
REPORTS = [
    'first-success-authentication-review.json',
    's14-s04-authentication-review.json',
    's05-s11-s12-authentication-review.json',
    's06-s08-s09-s10-authentication-review.json',
    's03-authentication-review.json',
    's00-authentication-review.json',
    's02-s13-authentication-review.json',
    's01-authentication-review.json',
]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def bind(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}


request_path = BASE / 'reader-pins/repository/verification/erdos128/session-3kmy/full-harness/requests/full-repair3-local.json'
request_bytes = request_path.read_bytes()
require(hashlib.sha256(request_bytes).hexdigest() == '5b06d30a759ad385e124a3e10d6ab1160bf28b54c779c97b116c8ad9e70c584a', 'Wrong request')
request = json.loads(request_bytes)
expected = {w['id']: w for w in request['workers']}
require(set(expected) == {f's{i:02d}' for i in range(16)}, 'Wrong worker universe')
workers, reviews, artifact_ids = {}, [], set()
numerical, fresh, common = set(), set(), None
identity = None
kernel_calls = 0
for filename in REPORTS:
    path = BASE / filename
    data = path.read_bytes()
    report = json.loads(data)
    require(report['status'] == 'SELECTED_SUCCESSFUL_WORKER_RECEIPT_OBJECT_PAIRS_AUTHENTICATED', 'Report not authenticated')
    require(report['run_id'] == 49256521557 and report['source_commit'] == request['source_commit'], 'Wrong run/source')
    require(report['request_sha256'] == bind(request_bytes)['sha256'], 'Wrong request binding')
    require(report['identity']['control_commit'] == '86bbe49ff89e03b4fc5b1e6bc17a63fe640b3936'
            and report['identity']['run_attempt'] == '1', 'Wrong event/attempt')
    if identity is None:
        identity = report['identity']
    require(report['identity'] == identity, 'Cross-run identity')
    require(report['runtime_fingerprint_sha256'] == 'e20341dcfe82c9ec43ce66603ee0e5743ba3124d9451b6ffd3c560b6049499c9'
            and report['legacy_basis_sha256'] == 'bbf231bb0ce78d02072e949da688c15d93a3698911adf67c4a74f8937d2785d4', 'Cross-runtime/basis')
    reviews.append({'path': filename, **bind(data)})
    for worker in report['workers']:
        role = worker['role']
        require(role in expected and role not in workers, 'Unexpected/duplicate worker')
        raw = (BASE / 'verified-success-receipts' / role / 'proof/verdict.json').read_bytes()
        require(bind(raw) == worker['raw_verdict'], 'Authenticated verdict changed')
        verdict = json.loads(raw)
        require(verdict['status'] == 'passed' and verdict['identity'] == identity
                and verdict['request'] == bind(request_bytes), 'Wrong raw verdict identity')
        nums = [x['module'] for x in verdict['checked_numerical']]
        defs = [x['module'] for x in verdict['compiled']]
        commons = [x['module'] for x in verdict['checked_common']]
        require(nums == expected[role]['numerical'] and defs == expected[role]['deferred'], 'Coverage differs from request')
        require(len(nums) == len(set(nums)) and numerical.isdisjoint(nums), 'Duplicate numerical module')
        require(len(defs) == len(set(defs)) and fresh.isdisjoint(defs), 'Duplicate fresh module')
        if common is None:
            common = commons
        require(commons == common and len(common) == 8, 'Wrong common coverage')
        numerical.update(nums)
        fresh.update(defs)
        kernel_calls += verdict['current_kernel_checks']
        artifacts = [a for a in report['artifacts'] if a['role'] == role]
        require(len(artifacts) == 2 and {a['part'] for a in artifacts} == {'receipt', 'objects'}, 'Wrong pair')
        for artifact in artifacts:
            require(artifact['artifact_id'] not in artifact_ids, 'Reused artifact ID')
            artifact_ids.add(artifact['artifact_id'])
        workers[role] = {'current_numerical_kernels': len(nums), 'current_fresh_compile_kernel_pairs': len(defs),
                         'current_common_kernels': len(common), 'verdict': bind(raw),
                         'authentication_review': filename, 'artifacts': artifacts}
require(set(workers) == set(expected) and len(numerical) == 1890 and len(fresh) == 247, 'Incomplete exact16 coverage')
require(numerical.isdisjoint(fresh) and not set(common).intersection(numerical | fresh), 'Partition overlap')
require(len(artifact_ids) == 32 and kernel_calls == 2265, 'Wrong current artifact/kernel count')
result = {
    'schema_version': 1, 'session_id': 'sess-20261214-0602-3kmy',
    'status': 'ALL_16_CURRENT_WORKER_RECEIPT_OBJECT_PAIRS_INDEPENDENTLY_AUTHENTICATED',
    'identity': identity, 'source_commit': request['source_commit'], 'source_tree': request['source_tree'],
    'request': bind(request_bytes), 'completed_workers': len(workers), 'current_original_artifacts': len(artifact_ids),
    'disjoint_numerical_kernels': len(numerical), 'strict_fresh_compile_kernel_pairs': len(fresh),
    'common_modules': common, 'repeated_common_kernel_calls': 128, 'total_current_worker_kernel_calls': kernel_calls,
    'unique_worker_kernel_modules': len(numerical) + len(fresh) + len(common),
    'same_run_final_join_complete': False, 'final_fresh_modules_still_require_separate_gate': 103,
    'registered_theorem_completion_claimed': False,
    'boundary': 'This aggregates the actual independently authenticated workers of49256521557/attempt1/sourcea566 only. It accepts neither the final103-module donor/support assembly nor another source/run/attempt. Historical951 raw compile logs remain unauthenticated; current independent kernels cover their exact imported objects.',
    'component_reviews': reviews, 'workers': workers,
}
output = BASE / 'all16-worker-authentication-summary.json'
output.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
print(json.dumps({'path': str(output), **bind(output.read_bytes()),
                  'workers': len(workers), 'numerical': len(numerical), 'fresh': len(fresh), 'kernel_calls': kernel_calls}))
