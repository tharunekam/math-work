"""Read the exact current final artifact; success requires every original final gate.

Failed artifacts are authenticated as diagnostics only. Their object-less partial
compile records never become accepted final proofs through this reader.
"""
import argparse
import ast
import hashlib
import io
import json
import re
import sys
import tarfile
import tempfile
import urllib.request
import zipfile
from pathlib import Path

sys.dont_write_bytecode = True
BASE = Path(__file__).resolve().parent
HARNESS = BASE / 'reader-pins/repository/verification/erdos128/session-3kmy/full-harness'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def bind(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}


def check(data, expected):
    actual = bind(data)
    require(all(actual[k] == expected[k] for k in actual), 'Exact byte binding mismatch')
    return actual


def read_json(path):
    return json.loads(Path(path).read_bytes())


parser = argparse.ArgumentParser()
parser.add_argument('--transports', type=Path, required=True)
parser.add_argument('--output', type=Path, required=True)
args = parser.parse_args()
rows = read_json(args.transports)
request_bytes = (HARNESS / 'requests/full-repair3-local.json').read_bytes()
require(bind(request_bytes)['sha256'] == '5b06d30a759ad385e124a3e10d6ab1160bf28b54c779c97b116c8ad9e70c584a', 'Wrong frozen request')
request = json.loads(request_bytes)
for name, expected in request['harness_files'].items():
    check((HARNESS / name).read_bytes(), expected)
sys.path.insert(0, str(HARNESS))
from bundle import context
from join import validate_commands
from run import runtime_fingerprint
from validate import COMMON, canonical_digest, safe_path, validate_request, validate_partitions

validate_request(request)
history = HARNESS.parent / 'history'
for filename in ['source-index.json', 'source-plan.json', 'source-imports.json']:
    expected = next(d for d in request['data'] if d['path'].endswith('/' + filename))
    check((history / filename).read_bytes(), expected)
source_index = read_json(history / 'source-index.json')
partitions = validate_partitions(request, read_json(history / 'source-plan.json'), read_json(history / 'source-imports.json'))
summary_path = BASE / 'all16-worker-authentication-summary.json'
summary_bytes = summary_path.read_bytes()
require(bind(summary_bytes)['sha256'] == '9bdf1d686482a9ada9aeaa425be189a5e61a9117b631acab31270d6abd183b5d', 'Wrong independently authenticated16-worker summary')
summary = json.loads(summary_bytes)
identity = summary['identity']
require(summary['completed_workers'] == 16 and summary['current_original_artifacts'] == 32, 'Incomplete worker evidence')
basis = read_json(BASE / 'reader-pins/historical-basis/legacy-basis.json')
require(canonical_digest(basis) == 'bbf231bb0ce78d02072e949da688c15d93a3698911adf67c4a74f8937d2785d4', 'Wrong immutable basis')
fingerprint = 'e20341dcfe82c9ec43ce66603ee0e5743ba3124d9451b6ffd3c560b6049499c9'

# Reuse only the exact byte-authentication helper from the already published
# current-worker reader. Its source is pinned before this function is loaded.
reader = (BASE / 'authenticate_selected_workers.py').read_bytes()
require(bind(reader)['sha256'] == '98fa5926639c6c78dac0ff0c08658d398655f5c71cf4f65fd93b5ac7b35d57b5', 'Transport reader changed')
tree = ast.parse(reader)
definition = [node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name == 'bundle']
require(len(definition) == 1, 'Missing exact transport helper')
artifact_reports = []
exec(compile(ast.Module(body=definition, type_ignores=[]), '<pinned-current-bundle-reader>', 'exec'), globals())
selected = {}
for row in rows:
    match = re.fullmatch(r'e1283kmy-full-(receipt|objects)-final-49256521557-1', row['artifact']['name'])
    require(match is not None and match.group(1) not in selected, 'Unexpected or duplicate final artifact')
    selected[match.group(1)] = row
require('receipt' in selected, 'Final original receipt is required')
receipt, members = bundle(selected['receipt'], 'receipt', 'final')
verdict = json.loads(members['proof/verdict.json'])
require(verdict['kind'] == 'E128_FIN10_FULL_RECEIPT' and verdict['schema_version'] == 1
        and verdict['role'] == 'final' and receipt['context'] == context(verdict), 'Wrong final context')
for key, expected in [('identity', identity), ('source_commit', request['source_commit']),
                      ('source_tree', request['source_tree']), ('request', bind(request_bytes))]:
    require(verdict[key] == expected, 'Cross-run/source/request: ' + key)
check(members['proof/request.json'], verdict['request'])
require(members['proof/request.json'] == request_bytes, 'Different request bytes')
runtime = json.loads(members['proof/runtime.json'])
check(members['proof/runtime.json'], verdict['runtime'])
require(runtime_fingerprint(runtime) == verdict['runtime_fingerprint']
        and canonical_digest(verdict['runtime_fingerprint']) == fingerprint
        and verdict['runtime_fingerprint_sha256'] == fingerprint, 'Runtime fingerprint mismatch')
commands = json.loads(members['proof/commands.json'])
for command in commands:
    for stream in ['stdout', 'stderr']:
        path = safe_path(command[stream]['path'])
        require(len(path.parts) == 1, 'Escaping raw stream')
        check(members['proof/' + path.as_posix()], command[stream])

owned = request['common_sources'] + request['geometry'] + [request['geometry_contract']] + request['exceptional'] + request['support']
for i, entry in enumerate(owned + request['data']):
    found = [c for c in commands if c['label'] == f'source-{i:03d}']
    require(len(found) == 1, 'Missing exact committed source read')
    command = found[0]
    require(command['command'] == ['git', 'show', request['source_commit'] + ':' + entry['path']]
            and command['exit_code'] == 0 and not command.get('timed_out') and not command.get('launch_error'), 'Wrong source read')
    check(members['proof/' + command['stdout']['path']], entry)
for i, entry in enumerate(request['overrides']):
    found = [c for c in commands if c['label'] == f'override-{i:03d}']
    require(len(found) == 1, 'Missing current source override')
    command = found[0]
    require(command['command'] == ['git', 'show', request['source_commit'] + ':' + entry['path']]
            and command['exit_code'] == 0 and not command.get('timed_out') and not command.get('launch_error'), 'Wrong override read')
    check(members['proof/' + command['stdout']['path']], entry)
    check(members['proof/original-overridden/' + entry['module'] + '.lean'], source_index[entry['module']])

output_dir = BASE / 'verified-final-receipt'
output_dir.mkdir(exist_ok=True)
for name in ['verdict.json', 'commands.json', 'runtime.json', 'request.json']:
    (output_dir / name).write_bytes(members['proof/' + name])
if verdict['status'] != 'passed':
    require(verdict['status'] == 'failed' and set(selected) == {'receipt'}, 'Unexpected failed-artifact shape')
    failures = []
    for i, command in enumerate(commands):
        if command['exit_code'] != 0 or command.get('timed_out') or command.get('launch_error'):
            failures.append({'index': i, **command})
            for stream in ['stdout', 'stderr']:
                (output_dir / command[stream]['path']).write_bytes(members['proof/' + command[stream]['path']])
    report = {'schema_version': 1, 'status': 'FINAL_FAILURE_ARTIFACT_AUTHENTICATED_DIAGNOSTIC_ONLY',
              'identity': identity, 'source_commit': request['source_commit'], 'request': bind(request_bytes),
              'error': verdict.get('error'), 'reported_completed_compile_kernel_pairs': len(verdict['compiled']),
              'accepted_final_objects': 0, 'full_donor_proved': False, 'artifacts': artifact_reports,
              'failure_commands': failures,
              'boundary': 'Exact artifact/raw-source/runtime bytes authenticated. No final proof is accepted. The failed production bundle omits compiled object bodies; completed command records alone are not new accepted object receipts.'}
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'report': str(args.output), **bind(args.output.read_bytes()), 'status': report['status']}))
    sys.exit(0)

require(set(selected) == {'receipt', 'objects'}, 'Successful final needs its complete object artifact')
objects, object_members = bundle(selected['objects'], 'objects', 'final')
require(objects['context'] == receipt['context'], 'Final object context mismatch')
require(all(c['exit_code'] == 0 and not c.get('timed_out') and not c.get('launch_error') for c in commands), 'Unsuccessful command in passed final')
require(verdict['legacy_basis_sha256'] == canonical_digest(basis)
        and json.loads(members['proof/legacy-basis.json']) == basis
        and verdict['legacy_basis_unchanged_at_completion'] is True, 'Changed legacy basis')
require(verdict['historical_boundaries'] == request['historical_boundaries']
        and verdict['ordinary_reuse']['historical_old_raw_compile_log_boundary'] is False, 'Historical limitation changed')
final_modules = [e['module'] for e in request['geometry']] + [request['geometry_contract']['module']]
final_modules += [e['module'] for e in request['exceptional']] + partitions['aggregate']
final_modules += [e['module'] for e in request['support']]
require(len(final_modules) == len(set(final_modules)) == 103, 'Wrong final module set')
require([x['module'] for x in verdict['checked_common']] == list(COMMON)
        and verdict['checked_numerical'] == []
        and [x['module'] for x in verdict['compiled']] == final_modules, 'Wrong final compile/kernel coverage')
require(all('compile_command_index' in x for x in verdict['compiled'])
        and all('compile_command_index' not in x for x in verdict['checked_common']),
        'All103 fresh modules need strict compilation; imported common records are kernel-only')
require(verdict['current_kernel_checks'] == 111 and verdict['strict_compile_count'] == 103
        and verdict['unique_checked_modules'] == 2248, 'Wrong final counters')
with tempfile.TemporaryDirectory(prefix='validate-final-', dir=BASE) as temp:
    proof = Path(temp)
    for name, data in members.items():
        if name.startswith('proof/') and '/' not in name[len('proof/'):]:
            (proof / name[len('proof/'):]).write_bytes(data)
    validate_commands(proof, verdict, runtime)
for item in verdict['checked_common']:
    require({k: item[k] for k in ['module', 'source', 'files']} == basis[item['module']], 'Different final common object')
expected_sources = dict(source_index)
expected_sources.update({e['module']: e for e in owned})
expected_files = {}
for item in verdict['compiled']:
    module = item['module']
    expected = expected_sources[module]
    require(item['source'] == {k: expected[k] for k in ['bytes', 'sha256', 'git_blob']}, 'Changed fresh final source')
    require(module + '.olean' in item['files'], 'Missing primary final object')
    for name, expected in item['files'].items():
        require(name in {module + s for s in ['.olean', '.olean.private', '.olean.server', '.ir']}
                and name not in expected_files, 'Wrong/duplicate final object member')
        check(object_members[name], expected)
        expected_files[name] = expected
require(objects['object_modules'] == verdict['compiled'] and objects['files'] == expected_files
        and set(object_members) == set(expected_files), 'Incomplete final object body coverage')

joined = verdict['joined_workers']
require(json.loads(members['proof/joined-worker-authentication.json']) == joined
        and joined['status'] == 'all_same_run_workers_authenticated', 'Missing raw same-run join')
for key, expected in [('identity', identity), ('request', bind(request_bytes)), ('source_commit', request['source_commit']),
                      ('runtime_fingerprint_sha256', fingerprint), ('legacy_basis_sha256', canonical_digest(basis))]:
    require(joined[key] == expected, 'Join identity mismatch')
require(joined['unique_numerical_kernels'] == 1890 and joined['fresh_deferred_compiles_and_kernels'] == 247
        and joined['same_original_common_objects'] == 8 and joined['old_951_raw_compile_logs_reauthenticated'] is False,
        'Wrong joined coverage/limitation')
index = json.loads(members['proof/worker-artifact-index.json'])
downloads = json.loads(members['proof/worker-artifact-download-report.json'])
require(index['identity'] == downloads['identity'] == identity and downloads['all_original_zip_digests_matched'] is True, 'Wrong transport join identity')
expected_keys = {part + '-' + role for role in summary['workers'] for part in ['receipt', 'objects']}
require(set(index['artifacts']) == expected_keys and len(downloads['artifacts']) == 32
        and {x['key'] for x in downloads['artifacts']} == expected_keys, 'Incomplete artifact join')
require([w['role'] for w in joined['workers']] == [w['id'] for w in request['workers']], 'Wrong joined worker order')
all_imported = {}
for worker in joined['workers']:
    role = worker['role']
    accepted = summary['workers'][role]
    raw_verdict = (BASE / 'verified-success-receipts' / role / 'proof/verdict.json').read_bytes()
    raw_commands = (BASE / 'verified-success-receipts' / role / 'proof/commands.json').read_bytes()
    require(worker['status'] == 'passed' and worker['verdict'] == bind(raw_verdict) == accepted['verdict']
            and worker['commands'] == bind(raw_commands), 'Joined another worker body')
    require(worker['numerical_kernels'] == accepted['current_numerical_kernels']
            and worker['strict_deferred_compiles_and_kernels'] == accepted['current_fresh_compile_kernel_pairs'], 'Wrong joined worker count')
    for part in ['receipt', 'objects']:
        manifest_bytes = (BASE / 'success-bundles' / (part + '-' + role) / 'manifest.json').read_bytes()
        manifest = json.loads(manifest_bytes)
        expected_artifact = next(a for a in accepted['artifacts'] if a['part'] == part)
        require(bind(manifest_bytes) == expected_artifact['manifest'], 'Accepted manifest changed')
        if part == 'receipt':
            require(manifest['files']['proof/verdict.json'] == bind(raw_verdict)
                    and manifest['files']['proof/commands.json'] == bind(raw_commands),
                    'Cached worker bodies differ from their authenticated original receipt')
        field = 'receipt_manifest' if part == 'receipt' else 'object_manifest'
        require(worker[field] == bind(manifest_bytes), 'Final joined a different manifest')
        key = part + '-' + role
        artifact = index['artifacts'][key]
        require(artifact['id'] == expected_artifact['artifact_id'] and artifact['size_in_bytes'] == expected_artifact['zip_bytes']
                and artifact['digest'] == 'sha256:' + expected_artifact['zip_sha256']
                and artifact['name'] == f'e1283kmy-full-{part}-{role}-49256521557-1'
                and artifact['workflow_run']['id'] == 49256521557
                and artifact['workflow_run']['head_sha'] == identity['control_commit'], 'Different original joined artifact')
        download = next(x for x in downloads['artifacts'] if x['key'] == key)
        archive_name = 'evidence.tar.gz' if part == 'receipt' else 'objects.tar.gz'
        require(download['artifact_id'] == artifact['id'] and download['members'] == {
            'manifest.json': bind(manifest_bytes), archive_name: {k: manifest['archive'][k] for k in ['bytes', 'sha256', 'git_blob']}}, 'Wrong joined transport body')
    for item in json.loads(raw_verdict)['compiled']:
        for name, expected in item['files'].items():
            require(name not in all_imported, 'Duplicate imported fresh object')
            all_imported[name] = expected
require(joined['imported_object_files'] == all_imported, 'Wrong exact247 imported object union')

all_modules = list(COMMON) + partitions['numerical'] + partitions['deferred'] + final_modules
require(len(all_modules) == len(set(all_modules)) == 2248, 'Wrong complete dependency closure')
audit_source = ''.join('import ' + m + '\n' for m in all_modules)
audit_source += '\n'.join('#print axioms ' + name for name in request['theorems']) + '\n'
audit = verdict['named_axioms']
check(audit_source.encode(), audit['source'])
named = [i for i, c in enumerate(commands) if c['label'] == 'named-axioms']
require(named == [audit['command_index']], 'Missing/duplicate final named audit')
command = commands[named[0]]
require(command['command'] == [runtime['compiler'], '-j1', '-DElab.async=false', '-DwarningAsError=true', 'E128FullAxiomAudit3kmy.lean']
        and command['cwd'] == verdict['build_directory']
        and named[0] > max(x['kernel_command_index'] for x in verdict['compiled']), 'Wrong fresh named audit invocation/order')
stdout = members['proof/' + command['stdout']['path']]
stderr = members['proof/' + command['stderr']['path']]
require(not re.search(rb'\b(?:error|warning):|sorryAx|declaration uses .sorry.', stdout + stderr), 'Named audit diagnostic')
output, axioms = stdout.decode(), {}
reported_names = re.findall(r"'([^'\r\n]+)' (?:depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)", output)
require(reported_names == request['theorems'], 'Unexpected, missing, duplicated or reordered named axiom report')
allowed = set(read_json(HARNESS / 'pins.json')['allowed_axioms'])
require(allowed == {'propext', 'Classical.choice', 'Quot.sound'}, 'Wrong axiom policy')
for name in request['theorems']:
    reports = re.findall(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", output)
    empty = re.findall(r"'" + re.escape(name) + r"' does not depend on any axioms", output)
    require(len(reports) + len(empty) == 1, 'Missing/duplicate axiom target')
    actual = {a.strip() for a in reports[0].split(',') if a.strip()} if reports else set()
    require(actual <= allowed, 'Unapproved final axiom')
    axioms[name] = sorted(actual)
require(len(axioms) == 24 and audit['axioms'] == axioms, 'Wrong exact final axiom reports')
require(verdict['closed_fin10_donor'] == 'proved'
        and verdict['selected_59_support_endpoint'] == 'proved_with_original_support_hypothesis'
        and verdict['scope'] == request['interpretation'] and verdict['registered_stock_verdict'] is None, 'Changed mathematical scope')
report = {'schema_version': 1, 'status': 'CURRENT_FINAL_DONOR_AND_SUPPORTED_ENDPOINT_FULLY_AUTHENTICATED',
          'identity': identity, 'source_commit': request['source_commit'], 'request': bind(request_bytes),
          'all16_worker_summary': bind(summary_bytes), 'artifacts': artifact_reports,
          'current_strict_final_compiles': 103, 'current_final_kernel_checks': 111,
          'complete_unique_checked_modules': 2248, 'exact_named_axiom_reports': axioms,
          'closed_fin10_donor': True, 'selected_59_support_endpoint': 'original support hypothesis retained',
          'registered_stock_verdict': None, 'registered_universal_theorem_claimed': False,
          'actual_new_final_object_files': expected_files,
          'boundary': 'Only this exact sourcea566/run49256521557/attempt1 endpoint and supported lift are accepted. No universal registered16-vertex H2/root theorem or another source/run is claimed. Older951 raw compile logs remain unauthenticated; their exact imported objects have current independent kernel coverage.'}
for name in ['joined-worker-authentication.json', 'worker-artifact-index.json', 'worker-artifact-download-report.json']:
    (output_dir / name).write_bytes(members['proof/' + name])
(output_dir / 'named-axioms.stdout').write_bytes(stdout)
(output_dir / 'named-axioms.stderr').write_bytes(stderr)
(output_dir / 'reconstructed-named-audit.lean').write_text(audit_source)
args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps({'report': str(args.output), **bind(args.output.read_bytes()), 'status': report['status']}))
