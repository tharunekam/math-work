#!/usr/bin/env python3
"""Authenticate the actual row740 receipt and artifact; never runs Lean."""
from pathlib import Path, PurePosixPath
import base64
import datetime
import hashlib
import json
import re
import stat
import zipfile
import zlib

HERE = Path(__file__).parent
RUN = 49251298860
JOB = 151521772751
CONTROL = '8223439d0dde70f1d175973f78713ca4f01efeb3'
SOURCE = 'df37b2cf4d255edbd20ee3d17c3d5435f4847b7a'
VERIFIER_SHA = 'ab3610371a6e1c52489a29736e4737e822d784f6e8a08b5548cc5002e7eeea1f'
AUDIT_SHA = '9a60372a599313b863e88bba44a06f62c6a6b009e03be574c712c88bee30e562'
ZIP_SHA = 'f0bc8598514c59bdaee8cab0cdeaf926f7797359bbde9442b9f6ec2a4da3eb12'
PREFIX = 'verification/erdos1052/session-3beb/rows737-739-740'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def write_json(name, obj):
    target = HERE / name
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open('xb') as stream:
        stream.write((json.dumps(obj, indent=2, sort_keys=True) + '\n').encode('utf-8'))

def write_exact(target, data):
    target.parent.mkdir(parents=True, exist_ok=True)
    if target.exists():
        assert target.read_bytes() == data, target
    else:
        with target.open('xb') as stream:
            stream.write(data)

def safe_path(name):
    assert isinstance(name, str) and name and not name.startswith('/')
    assert not set(PurePosixPath(name).parts) & {'..', '.'}
    assert '\\' not in name and '\0' not in name

def binding(data):
    return {'bytes': len(data), 'sha256': sha(data)}

def main():
    meta = json.loads((HERE / 'metadata.json').read_bytes().decode('utf-8'))
    run, artifact, request = meta['run'], meta['artifact'], meta['request']
    assert run['id'] == RUN and run['run_attempt'] == 1 and run['head_sha'] == CONTROL
    assert run['status'] == 'completed' and run['conclusion'] == 'success'
    job = next(j for j in meta['jobs'] if j['id'] == JOB)
    assert job['name'] == 'verify (740)' and job['run_id'] == RUN
    assert job['status'] == 'completed' and job['conclusion'] == 'success'
    assert all(s['status'] == 'completed' and s['conclusion'] == 'success' for s in job['steps'])
    assert artifact['id'] == 16734272269 and artifact['size_in_bytes'] == 4511198
    assert artifact['digest'] == 'sha256:' + ZIP_SHA and artifact['expired'] is False
    assert artifact['workflow_run']['id'] == RUN and artifact['workflow_run']['head_sha'] == CONTROL
    assert request['source_commit'] == SOURCE and request['verifier_sha256'] == VERIFIER_SHA
    assert request['construction_audit_sha256'] == AUDIT_SHA
    encoded = ''.join((HERE / 'job-log.base64').read_bytes().decode('utf-8').splitlines())
    log = base64.b64decode(encoded, validate=True)
    assert base64.b64encode(log).decode() == encoded
    assert len(log) == meta['reconstruction']['raw_log_utf8_bytes']
    assert sha(log) == meta['reconstruction']['raw_log_sha256']
    raw = log.decode('utf-8')
    write_exact(HERE / 'job.log', log)
    chunks, events, finals = [], [], []
    for line in raw.splitlines():
        for marker, target in [('E1052_TEXT ', chunks), ('E1052_STAGE ', events), ('E1052_RESULT ', finals)]:
            if marker in line:
                data = line.split(marker, 1)[1]
                if data.startswith('{'):
                    target.append(json.loads(data))
    assert len(finals) == 1 and len(events) == 77 and len(chunks) == 337
    by_path = {}
    for part in chunks:
        safe_path(part['path'])
        by_path.setdefault(part['path'], []).append(part)
    decoded = {}
    for path, pieces in by_path.items():
        first = pieces[0]
        assert len(pieces) == first['chunk_count']
        data = b''
        for index, piece in enumerate(pieces):
            assert piece['chunk_index'] == index and piece['chunk_count'] == len(pieces)
            assert piece['bytes'] == first['bytes'] and piece['sha256'] == first['sha256']
            chunk = base64.b64decode(piece['base64'], validate=True)
            assert base64.b64encode(chunk).decode() == piece['base64']
            assert len(chunk) == min(6144, first['bytes'] - index * 6144)
            data += chunk
        assert binding(data) == {'bytes': first['bytes'], 'sha256': first['sha256']}
        assert data.decode('utf-8').encode() == data
        decoded[path] = data
        target = HERE / 'text-evidence' / path
        write_exact(target, data)
    assert len(decoded) == 314 and sum(map(len, decoded.values())) == 265903
    final = json.loads(decoded['final-result.json'])
    assert finals[0] == final
    assert final['status'] == 'PASS' and final['row'] == 740 and final['source_commit'] == SOURCE
    assert final['audit_sha256'] == AUDIT_SHA and final['verifier_source']['sha256'] == VERIFIER_SHA
    assert final['stages'] == events and final['post_check_identity_matches'] is True
    assert final['expected_counts'] == {'actual_commands': 77, 'bound_inputs': 40, 'cursors': 32,
        'kernel_replays': 38, 'project_modules': 37, 'row_proof_modules': 34,
        'sealed_modules': 38, 'segments': 31, 'strict_compilations': 38}
    assert final['limits'] == {'seconds_per_process': 300, 'rss_limit_mib': 3500,
                              'threads': 1, 'rss_scope': 'actual process and descendants'}
    imports = json.loads(decoded['imports.json'])
    order = imports['project_order']
    assert final['required_project_modules'] == order and len(order) == len(set(order)) == 37
    assert order[0] == 'PureNumericDefault' and order[-1] == 'lemmas.E1052Session3beb.Row740.Assembly'
    assert imports['fresh_root'] == 'PureNumericDefault'
    assert imports['contract_guard_imports'] == [order[-1]]
    graph = imports['graph']
    assert set(graph) == set(order)
    assert 'Init' in graph['PureNumericDefault'] and len(graph['PureNumericDefault']) == 32
    assert all(dep == 'Init' or dep.startswith('Init.') for dep in graph['PureNumericDefault'])
    for index, name in enumerate(order[1:], 1):
        assert all(dep in order[:index] for dep in graph[name])
    build = '/home/runner/work/math-work/math-work/results/build'
    source = '/home/runner/work/math-work/math-work/source'
    sdk = '/home/runner/work/_temp/lean-4.33.1-linux'
    expected = [('00-toolchain-version', [sdk + '/bin/lean', '--version'], build)]
    def compile_command(module, source_path):
        return [sdk + '/bin/lean', '-j1', '-M3500', '-DwarningAsError=true', '-o',
                build + '/' + module.replace('.', '/') + '.olean', source_path]
    expected.append(('01-compile-fresh-root', compile_command('PureNumericDefault', 'PureNumericDefault.lean'), build))
    expected.append(('02-kernel-fresh-root', [sdk + '/bin/leanchecker', '--fresh', '-v', 'PureNumericDefault'], build))
    for index, module in enumerate(order[1:], 3):
        short = module.rsplit('.', 1)[-1]
        expected.append((f'{index:02}-compile-{short}', compile_command(module, module.replace('.', '/') + '.lean'), source))
        expected.append((f'{index:02}-kernel-{short}', [sdk + '/bin/leanchecker', '-v', module], build))
    guard = 'E1052RecoveryContractsRow740'
    expected.append(('90-explicit-contracts', compile_command(guard, guard + '.lean'), build))
    expected.append(('91-kernel-explicit-contracts', [sdk + '/bin/leanchecker', '-v', guard], build))
    assert len(expected) == len(events) == 77
    previous = ''
    for event, (label, command, cwd) in zip(events, expected):
        assert event['stage'] == label and event['command'] == command and event['cwd'] == cwd
        assert event['exit_code'] == 0 and event['stopped_by'] is None and event['monitor_error'] is None
        assert event['timeout_seconds'] == 300 and event['rss_limit_mib'] == 3500
        assert event['max_sampled_process_tree_rss_kib'] <= 3500 * 1024
        assert 0 <= event['elapsed_seconds'] <= 300
        assert event['lean_path'] == build
        assert event['started_at'] >= previous
        previous = event['started_at']
        prefix = 'stages/' + label
        assert json.loads(decoded[prefix + '.receipt.json']) == event
        reserved = json.loads(decoded[prefix + '.reservation.json'])
        assert reserved['command'] == command and reserved['cwd'] == cwd
        assert reserved['reserved_at'] <= event['started_at']
        for stream in ('stdout', 'stderr'):
            stream_path = prefix + '.' + stream + '.log'
            assert event[stream] == dict(binding(decoded[stream_path]), path=stream_path)
        assert event['stderr']['bytes'] == 0
        if '/bin/lean' == command[0][-9:] and '-o' in command and label != '90-explicit-contracts':
            assert event['stdout']['bytes'] == 0
    contract = decoded['stages/90-explicit-contracts.stdout.log'].decode()
    axiom_lines = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", contract, re.M)
    names = ['E1052H3Ced9.Remaining.Ordinary6637.' + name for name in ('position', 'accepted', 'closed')]
    assert [name for name, _ in axiom_lines] == names
    axioms = {}
    for name, raw_axioms in axiom_lines:
        constants = [re.sub(r'\.\{[^{}\n]*\}$', '', atom.strip()) for atom in raw_axioms.split(',') if atom.strip()]
        assert set(constants) <= ALLOWED
        axioms[name] = {'constants': constants, 'raw_pp_all': raw_axioms}
    assert axioms == final['axioms'] == json.loads(decoded['axioms.json'])
    zip_bytes = (HERE / 'artifact.zip').read_bytes()
    assert len(zip_bytes) == artifact['size_in_bytes'] and sha(zip_bytes) == ZIP_SHA
    members, retained = {}, {}
    with zipfile.ZipFile(HERE / 'artifact.zip') as archive:
        infos = archive.infolist()
        assert len(infos) == 400 and len({info.filename for info in infos}) == 400
        for info in infos:
            safe_path(info.filename)
            assert not info.is_dir() and not stat.S_ISLNK(info.external_attr >> 16) and not info.flag_bits & 1
            data = archive.read(info)
            assert len(data) == info.file_size and zlib.crc32(data) & 0xffffffff == info.CRC
            members[info.filename] = dict(binding(data), crc32=f'{info.CRC:08x}', compressed_bytes=info.compress_size)
            if not info.filename.endswith('.olean'):
                retained[info.filename] = data
    assert sum(item['bytes'] for item in members.values()) == 15522987
    for path, data in decoded.items():
        assert retained['results/' + path] == data
    assert json.loads(retained['setup/request.json']) == request
    assert sha(retained['setup/request.json']) == meta['request_body_sha256'] == '880f59b77427eca9131d3ece24feb45c181756d1483cab773e6a0fb81f540e79'
    assert retained['setup/runtime.exit'] == b'0\n'
    assert sha(retained['results/verifier-source.py']) == VERIFIER_SHA
    assert blob(retained['results/verifier-source.py']) == final['verifier_source']['git_blob_sha1']
    assert len(retained['results/verifier-source.py']) == final['verifier_source']['bytes'] == 31982
    assert sha(retained['results/source-snapshot/' + PREFIX + '/foundation/construction-audit.json']) == AUDIT_SHA
    inputs = json.loads(decoded['input-manifest.json'])
    assert len(inputs) == 40
    assert final['original_contract'] == {
        'git_blob_sha1':'76c74862a0e7dcb05c416ff29f678c22f3440406',
        'historical_claim_commit':'61fa3e91347285df3e135ed9ecc204f34b9a0f56',
        'mode':'ordinary','original_index':130,
        'path':'lemmas/E1052H3Ced9/remaining/CellOrdinary6637.lean',
        'sha256':'fd5fd13e281034e4a405b2912bb705d094286ca06a904021feb20dc915c56b7b'}
    assert final['replay_coverage']['fresh_core_and_foundation'] is True
    assert final['replay_coverage']['explicit_contract_module'] is True
    assert final['replay_coverage']['import_closed_project_modules'] == 37
    assert final['replay_coverage']['total_replayed_project_modules'] == 38
    static = json.loads((HERE / 'source-review/independent-source-workflow-review.json').read_bytes().decode('utf-8'))
    assert static['source_commit'] == SOURCE and static['checker_sha256'] == VERIFIER_SHA
    for path, item in inputs.items():
        data = retained['results/' + item['snapshot_path']]
        assert item['snapshot_path'] == 'source-snapshot/' + path
        assert binding(data) == {k: item[k] for k in ('bytes', 'sha256')}
        assert sha(data) == item['snapshot_sha256'] and blob(data) == item['git_blob_sha1']
        assert all(static['bound_files'][path][k] == item[k] for k in ('bytes', 'sha256', 'git_blob_sha1'))
    expected_modules = order + [guard]
    objects = json.loads(decoded['generated-objects.json'])
    assert set(objects) == {module.replace('.', '/') + '.olean' for module in expected_modules}
    actual_objects = {path.removeprefix('results/build/'): item for path, item in members.items()
                      if path.startswith('results/build/') and '.olean' in Path(path).name}
    assert set(actual_objects) == set(objects) and len(objects) == 38
    exact_members = {'results/' + path for path in decoded}
    exact_members |= {'results/' + item['snapshot_path'] for item in inputs.values()}
    exact_members |= {'results/build/' + path for path in objects}
    exact_members |= {
        'results/build/PureNumericDefault.lean',
        'results/build/E1052RecoveryContractsRow740.lean',
        'results/sdk-objects.json','results/verifier-source.py','results/process.lock',
        'setup/runtime.log','setup/runtime.exit','setup/request.json','setup/lean-version.txt'}
    assert set(members) == exact_members and len(exact_members) == 400
    for path, item in objects.items():
        assert {k:actual_objects[path][k] for k in ('bytes', 'sha256')} == item
    for name, expected_file in final['evidence_files'].items():
        assert binding(retained['results/' + name]) == expected_file
    inventory = json.loads(retained['results/sdk-objects.json'])
    assert len(inventory) == final['sdk_inventory']['object_count'] == 7496
    assert sha(retained['results/sdk-objects.json']) == '9ddaccf79b17a34fc3f8a24dd251733685b2e575c75e3ee5f3008635ed3422f7'
    assert binding(retained['results/sdk-objects.json']) == {k: final['sdk_inventory'][k] for k in ('bytes', 'sha256')}
    for name, item in inventory.items():
        safe_path(name)
        assert isinstance(item['bytes'], int) and item['bytes'] >= 0 and re.fullmatch('[0-9a-f]{64}', item['sha256'])
    for name, expected_sha in final['toolchain']['binary_sha256'].items():
        assert inventory['bin/' + name]['sha256'] == expected_sha
    assert final['toolchain']['binary_sha256'] == {'lean': request['lean_binary_sha256'], 'leanchecker': request['leanchecker_binary_sha256']}
    assert final['toolchain']['archive_sha256'] == request['lean_archive_sha256']
    assert final['toolchain']['archive_bytes'] == 570405234
    assert 'version 4.33.1,' in final['toolchain']['version'] and request['lean_commit'] in final['toolchain']['version']
    version = decoded['stages/00-toolchain-version.stdout.log']
    assert version == retained['setup/lean-version.txt'] and version.decode().strip() == final['toolchain']['version']
    guard_path = PREFIX + '/foundation/Row740ExplicitContracts3beb.lean'
    assert retained['results/build/E1052RecoveryContractsRow740.lean'] == retained['results/source-snapshot/' + guard_path]
    assert retained['results/build/PureNumericDefault.lean'] == retained['results/source-snapshot/lemmas/E1052H3Ced9/remaining/PureNumericDefault.lean']
    for name in graph:
        path = ('lemmas/E1052H3Ced9/remaining/PureNumericDefault.lean' if name == 'PureNumericDefault' else name.replace('.', '/') + '.lean')
        source_text = retained['results/source-snapshot/' + path].decode()
        actual_imports = re.findall(r'^import ([\w.]+)$', source_text, re.M)
        assert actual_imports == graph[name]
    summary = {'session_id': 'sess-20261214-0600-3beb', 'reviewer': '/root/audit_prs',
        'reviewed_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'run_id': RUN, 'job_id': JOB, 'run_attempt': 1, 'control_commit': CONTROL,
        'source_commit': SOURCE, 'gate_status': 'PASS',  'strict_compilations': 38,
         'kernel_replays': 38, 'actual_stages': 77, 'fresh_roots': 1, 'bound_sources': 40,
        'reconstructed_text_files': len(decoded), 'chunks': len(chunks),
        'canonical_contracts_and_standard_axioms': True,
        'all_commands_receipts_reservations_and_streams_match': True,
        'all_imports_sources_objects_and_sdk_inventory_bound': True,
        'verifier_sha256': VERIFIER_SHA, 'construction_audit_sha256': AUDIT_SHA,
        'final_result_sha256': sha(decoded['final-result.json']),
        'total_stage_seconds': round(sum(stage['elapsed_seconds'] for stage in events), 3),
        'max_stage_seconds': max(stage['elapsed_seconds'] for stage in events),
        'max_process_tree_rss_kib': max(stage['max_sampled_process_tree_rss_kib'] for stage in events),
        'archive': {'id': artifact['id'], 'bytes': len(zip_bytes), 'sha256': sha(zip_bytes),
            'all_members_crc_and_sha256_checked': True, 'members': len(members),
            'uncompressed_bytes': sum(item['bytes'] for item in members.values()),
            'project_object_files_authenticated': 38, 'sdk_inventory_entries_authenticated': len(inventory),
            'sdk_inventory_sha256': sha(retained['results/sdk-objects.json'])},
        'boundary': 'The original ZIP and every member were downloaded and authenticated. All 38 generated object bytes and the full 7496-entry SDK inventory were checked against the actual receipts. This is archive authentication and review of the existing native proof run; Lean was not rerun locally. Individual SDK object bytes are not in the artifact and were not independently redownloaded.',
        'whole_H3_proved': False, 'root_proved': False, 'stock_verdict': None}
    write_json('independent-review.json', summary)
    write_json('artifact-members.json', members)
    write_json('reconstructed-files.json', {path: binding(data) for path, data in decoded.items()})
    write_json('source-bindings.json', {path: static['bound_files'][path] for path in inputs})
    raw_archive_members = {}
    for path, data in sorted(retained.items()):
        if path.startswith('results/') and path[len('results/'):] in decoded:
            archive_path = 'text-evidence/' + path[len('results/'):]
        else:
            archive_path = 'artifact-evidence/' + path
            write_exact(HERE / archive_path, data)
        raw_archive_members[archive_path] = {
            **binding(data), 'git_blob_sha1': blob(data), 'zip_member': path,
            'CR': data.count(bytes([13])), 'LF': data.count(bytes([10]))}
    assert len(raw_archive_members) == 362
    write_json('archived-zip-text-files.json', raw_archive_members)
    print(json.dumps(summary, indent=2))

if __name__ == '__main__':
    main()
