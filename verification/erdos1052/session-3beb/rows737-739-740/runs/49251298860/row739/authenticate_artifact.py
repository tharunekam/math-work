#!/usr/bin/env python3
"""Read-only authentication of existing row739 logs and artifact; never runs Lean."""
import base64
import hashlib
import json
import re
import stat
import zipfile
import zlib
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path, PurePosixPath

HERE = Path(__file__).resolve().parent
IDENTITY = json.loads((HERE / 'execution-identity.json').read_bytes())
RUN_ID = IDENTITY['run_id']
JOB_ID = IDENTITY['job_id']
ATTEMPT = IDENTITY['run_attempt']
PREFIX = 'verification/erdos1052/session-3beb/rows737-739-740/'
SOURCE = 'df37b2cf4d255edbd20ee3d17c3d5435f4847b7a'
CONTROLS = IDENTITY['controls_commit']
AUDIT = '9a60372a599313b863e88bba44a06f62c6a6b009e03be574c712c88bee30e562'
VERIFIER = 'ab3610371a6e1c52489a29736e4737e822d784f6e8a08b5548cc5002e7eeea1f'
ORIGINAL = 'e3027c6ca97cf381423dc96efe28c387b6d74f4d3f06926b6f314412faf81f8a'
ORIGINAL_BLOB = '4996900761081831c64079d87c8583fabe74e5a7'
GUARD = 'af7a96af4e37069327aee2939c267ba4578a2ec2ebcfc89f502c35084ce4d783'
ARCHIVE = '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235'
BINARIES = {'lean': 'e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550',
            'leanchecker': '84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0'}
COUNTS = {'segments': 31, 'cursors': 32, 'row_proof_modules': 34, 'project_modules': 37,
          'sealed_modules': 38, 'strict_compilations': 38, 'kernel_replays': 38,
          'actual_commands': 77, 'bound_inputs': 40}
VERSION = 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def binding(data):
    return {'bytes': len(data), 'sha256': sha(data),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}


def safe_path(name):
    p = PurePosixPath(name)
    require(isinstance(name, str) and name and not p.is_absolute() and '\\' not in name
            and '..' not in p.parts and '.' not in p.parts and p.as_posix() == name,
            'Unsafe/noncanonical path: ' + repr(name))
    return p


def read_json(name):
    return json.loads((HERE / name).read_bytes())


def check_bytes(data, expected, label):
    got = binding(data)
    for key in ('bytes', 'sha256', 'git_blob_sha1'):
        if key in expected:
            require(got[key] == expected[key], label + ': ' + key)
    return got


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes((json.dumps(value, indent=2, sort_keys=True) + '\n').encode('utf-8'))


def main():
    require(type(RUN_ID) is int and RUN_ID > 0 and type(JOB_ID) is int and JOB_ID > 0
            and type(ATTEMPT) is int and ATTEMPT == 1 and isinstance(CONTROLS, str)
            and re.fullmatch('[0-9a-f]{40}', CONTROLS), 'Actual launch identifiers required')
    raw = (HERE / 'raw-job.log').read_bytes()
    check_bytes(raw, read_json('raw-job-log-binding.json'), 'raw job log')
    events = {'E1052_TEXT': [], 'E1052_STAGE': [], 'E1052_RESULT': []}
    for line in raw.decode('utf-8').splitlines():
        m = re.match(r'^\S+ (E1052_TEXT|E1052_STAGE|E1052_RESULT) (\{.*\})$', line)
        if m:
            events[m[1]].append(json.loads(m[2]))
    require(len(events['E1052_TEXT']) >= 314 and len(events['E1052_STAGE']) == 77
            and len(events['E1052_RESULT']) == 1, 'event counts')
    chunks = {}
    for item in events['E1052_TEXT']:
        name = item['path']; safe_path(name)
        index = item['chunk_index']; count = item['chunk_count']
        require(type(index) is int and type(count) is int and 0 <= index < count, 'chunk index')
        if name not in chunks:
            chunks[name] = {'meta': {k: item[k] for k in ('bytes', 'sha256', 'chunk_count')}, 'parts': {}}
        entry = chunks[name]
        require(entry['meta'] == {k: item[k] for k in ('bytes', 'sha256', 'chunk_count')}, 'chunk metadata')
        require(index not in entry['parts'], 'duplicate chunk')
        entry['parts'][index] = base64.b64decode(item['base64'], validate=True)
    exports = {}
    for name, entry in chunks.items():
        require(set(entry['parts']) == set(range(entry['meta']['chunk_count'])), 'missing chunk')
        data = b''.join(entry['parts'][i] for i in range(entry['meta']['chunk_count']))
        check_bytes(data, entry['meta'], 'text export ' + name)
        exports[name] = data
    require(len(exports) == 314, 'export count')
    js_manifest = read_json('log-reconstructed-manifest.json')
    require(set(exports) == set(js_manifest), 'independent text reconstruction set')
    for name, data in exports.items():
        check_bytes(data, js_manifest[name], 'independent text reconstruction ' + name)
    result = json.loads(exports['final-result.json'])
    require(result == events['E1052_RESULT'][0], 'result event and exported final differ')
    require(result['stages'] == events['E1052_STAGE'], 'stage events differ')
    require(result['status'] == 'PASS' and result['row'] == 739 and result['source_commit'] == SOURCE,
            'actual native outcome/source')
    require(result['audit_sha256'] == AUDIT and result['expected_counts'] == COUNTS, 'audit/count pin')
    require(result['post_check_identity_matches'] is True, 'producer identity check')
    require(result['toolchain']['archive_sha256'] == ARCHIVE and result['toolchain']['archive_bytes'] == 570405234
            and result['toolchain']['binary_sha256'] == BINARIES and result['toolchain']['version'] == VERSION,
            'toolchain identities')
    require(result['limits'] == {'rss_limit_mib': 3500, 'rss_scope': 'actual process and descendants',
                                'seconds_per_process': 300, 'threads': 1}, 'limits')
    imports = json.loads(exports['imports.json'])
    modules = ['PureNumericDefault', 'lemmas.H3ResidualF2f3.Composition', 'lemmas.H3SegmentedF2f3.Adapter',
               'lemmas.E1052Session3beb.Row739.Data', 'lemmas.E1052Session3beb.Row739.Initial']
    modules += ['lemmas.E1052Session3beb.Row739.Segment%03d' % i for i in range(31)]
    modules += ['lemmas.E1052Session3beb.Row739.Assembly']
    guard_module = 'E1052RecoveryContractsRow739'
    require(imports['project_order'] == modules == result['required_project_modules'], 'module closure')
    require(imports['fresh_root'] == 'PureNumericDefault' and imports['implicit_core_import'] == 'Init'
            and imports['contract_guard_imports'] == [modules[-1]], 'root and guard imports')
    require(set(imports['graph']) == set(modules), 'graph domain')
    seen = set()
    for mod in modules:
        for dep in imports['graph'][mod]:
            require(dep in seen or dep == 'Init' or dep.startswith('Init.'), 'import order/core closure')
        seen.add(mod)
    compiles = []; replays = []; stage_bindings = []
    for stage in result['stages']:
        name = stage['stage']
        receipt = json.loads(exports['stages/' + name + '.receipt.json'])
        reservation = json.loads(exports['stages/' + name + '.reservation.json'])
        require(receipt == stage, 'receipt/event mismatch ' + name)
        require(reservation['command'] == stage['command'] and reservation['cwd'] == stage['cwd']
                and datetime.fromisoformat(reservation['reserved_at']) <= datetime.fromisoformat(stage['started_at']),
                'reservation mismatch ' + name)
        require(stage['exit_code'] == 0 and stage['stopped_by'] is None and stage['monitor_error'] is None,
                'incomplete/failed native stage ' + name)
        require(stage['timeout_seconds'] == 300 and stage['rss_limit_mib'] == 3500
                and 0 <= stage['elapsed_seconds'] < 300
                and 0 <= stage['max_sampled_process_tree_rss_kib'] < 3500 * 1024, 'native stage bounds ' + name)
        for stream in ('stdout', 'stderr'):
            check_bytes(exports[stage[stream]['path']], stage[stream], name + ' ' + stream)
        require(exports[stage['stderr']['path']] == b'', 'nonempty stderr ' + name)
        cmd = stage['command']; exe = PurePosixPath(cmd[0]).name
        if exe == 'lean' and '-o' in cmd:
            require(cmd[1:4] == ['-j1', '-M3500', '-DwarningAsError=true'], 'strict compilation flags')
            output = cmd[cmd.index('-o') + 1]
            require('/results/build/' in output and output.endswith('.olean'), 'compile output path')
            compiles.append(output.split('/results/build/', 1)[1][:-6].replace('/', '.'))
        elif exe == 'leanchecker':
            mod = cmd[-1]; replays.append(mod)
            require(cmd[1:-1] == (['--fresh', '-v'] if mod == 'PureNumericDefault' else ['-v']), 'kernel flags')
            require(exports[stage['stdout']['path']] == ('replaying ' + mod + (' with --fresh' if mod == 'PureNumericDefault' else '') + '\n').encode(),
                    'native kernel marker ' + name)
        else:
            require(cmd[1:] == ['--version'] and name == '00-toolchain-version', 'unexpected native command')
        stage_bindings.append({'stage': name, 'exit_code': stage['exit_code'], 'elapsed_seconds': stage['elapsed_seconds'],
                               'max_sampled_process_tree_rss_kib': stage['max_sampled_process_tree_rss_kib'],
                               'stdout': stage['stdout'], 'stderr': stage['stderr'],
                               'receipt_sha256': sha(exports['stages/' + name + '.receipt.json']),
                               'reservation_sha256': sha(exports['stages/' + name + '.reservation.json'])})
    require(compiles == replays == modules + [guard_module], 'compile/kernel exact coverage')
    axiom_output = exports['stages/90-explicit-contracts.stdout.log'].decode()
    actual_axioms = {}
    for name, values in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", axiom_output, re.M):
        require(name not in actual_axioms, 'duplicate axiom report')
        actual_axioms[name] = [re.sub(r'\.\{[^{}]*\}$', '', x.strip()) for x in values.split(',') if x.strip()]
    names = ['E1052H3Ced9.Remaining.Ordinary23893.' + x for x in ('position', 'accepted', 'closed')]
    require(set(actual_axioms) == set(names), 'named axiom reports')
    for name in names:
        require(actual_axioms[name] == result['axioms'][name]['constants']
                and set(actual_axioms[name]) <= {'propext', 'Classical.choice', 'Quot.sound'}, 'axiom allowlist')
        require(name + ' :' in axiom_output, 'missing fully explicit type report')
    require(json.loads(exports['axioms.json']) == result['axioms'], 'axiom file/report mismatch')
    artifact = read_json('artifact-api.json'); run = read_json('run-api.json'); job = read_json('job-api.json')
    require(run['id'] == RUN_ID and run['head_sha'] == CONTROLS and run['run_attempt'] == ATTEMPT
            and run['status'] in {'in_progress', 'completed'}, 'run API binding')
    require(job['id'] == JOB_ID and job['run_id'] == run['id'] and job['status'] == 'completed' and job['conclusion'] == 'success', 'job API binding')
    require(type(artifact['id']) is int and artifact['name'] == f'e1052-row-739-3beb-{RUN_ID}-{ATTEMPT}'
            and artifact['workflow_run']['head_sha'] == CONTROLS
            and artifact['workflow_run']['id'] == run['id'], 'artifact API binding')
    zip_bytes = (HERE / 'artifact.zip').read_bytes()
    require(len(zip_bytes) == artifact['size_in_bytes'] and len(zip_bytes) > 0, 'ZIP byte count')
    require('sha256:' + sha(zip_bytes) == artifact['digest'], 'ZIP API digest')
    packet = HERE / 'packet'; packet.mkdir(exist_ok=True)
    members = {}; retrieved = {}; source_bindings = {}; object_bindings = {}
    with zipfile.ZipFile(HERE / 'artifact.zip') as z:
        infos = z.infolist()
        require(len(infos) == 400 and len({x.filename for x in infos}) == 400, 'ZIP count/duplicates')
        for info in infos:
            safe_path(info.filename)
            require(not info.is_dir() and not stat.S_ISLNK(info.external_attr >> 16) and not info.flag_bits & 1,
                    'ZIP directory/symlink/encryption')
            data = z.read(info)
            require(len(data) == info.file_size and zlib.crc32(data) & 0xffffffff == info.CRC, 'ZIP CRC/size')
            members[info.filename] = dict(binding(data), crc32='%08x' % info.CRC,
                                          compressed_bytes=info.compress_size, compression_type=info.compress_type)
            retrieved[info.filename] = data
        for name, data in exports.items():
            require(retrieved['results/' + name] == data, 'ZIP/export exact-byte mismatch ' + name)
            dest = packet / 'text' / name; dest.parent.mkdir(parents=True, exist_ok=True); dest.write_bytes(data)
        for name, pin in result['evidence_files'].items():
            check_bytes(retrieved['results/' + name], pin, 'bound evidence ' + name)
        objects = json.loads(exports['generated-objects.json'])
        require(len(objects) == 38 and set(objects) == {x.replace('.', '/') + '.olean' for x in modules + [guard_module]}, 'object manifest set')
        actual_objects = {x.removeprefix('results/build/') for x in retrieved if x.startswith('results/build/') and '.olean' in x}
        require(actual_objects == set(objects), 'unbound/sidecar native object')
        expected_members = {'results/' + x for x in exports} | {'results/build/' + x for x in objects}
        expected_members |= {'results/' + x['snapshot_path'] for x in json.loads(exports['input-manifest.json']).values()}
        expected_members |= {'results/process.lock', 'results/verifier-source.py', 'results/sdk-objects.json',
                             'results/build/PureNumericDefault.lean', 'results/build/E1052RecoveryContractsRow739.lean',
                             'setup/lean-version.txt', 'setup/request.json', 'setup/runtime.exit', 'setup/runtime.log'}
        require(set(retrieved) == expected_members, 'Artifact member coverage set')
        for name, pin in objects.items():
            object_bindings[name] = check_bytes(retrieved['results/build/' + name], pin, 'native object ' + name)
        inputs = json.loads(exports['input-manifest.json'])
        require(len(inputs) == 40, 'bound source count')
        actual_sources = {x.removeprefix('results/') for x in retrieved if x.startswith('results/source-snapshot/')}
        require(actual_sources == {x['snapshot_path'] for x in inputs.values()}, 'source snapshot exact set')
        for name, pin in inputs.items():
            require(pin['snapshot_path'] == 'source-snapshot/' + name and pin['snapshot_sha256'] == pin['sha256'], 'source path/hash')
            source_bindings[name] = check_bytes(retrieved['results/' + pin['snapshot_path']], pin, 'source input ' + name)
        original_path = 'lemmas/E1052H3Ced9/remaining/CellOrdinary23893.lean'
        require(source_bindings[original_path]['sha256'] == ORIGINAL and source_bindings[original_path]['git_blob_sha1'] == ORIGINAL_BLOB,
                'static original source pin')
        audit_path = PREFIX + 'foundation/construction-audit.json'
        guard_path = PREFIX + 'foundation/Row739ExplicitContracts3beb.lean'
        require(source_bindings[audit_path]['sha256'] == AUDIT and source_bindings[guard_path]['sha256'] == GUARD, 'audit/guard pin')
        source_audit = json.loads(retrieved['results/source-snapshot/' + audit_path])
        require(isinstance(source_audit['rows'], list) and [r['packet'] for r in source_audit['rows']] == [737, 739, 740], 'audited row set')
        row_audit = next(r for r in source_audit['rows'] if r['packet'] == 739)
        require(row_audit['segments'] == 31 and row_audit['cursor_count'] == 32
                and row_audit['base'] == 23893 and row_audit['original_index'] == 807
                and row_audit['mode'] == 'ordinary' and row_audit['exact_textual_signature_match'] ==
                {'position': True, 'accepted': True, 'closed': True}, 'audited original contract/count')
        require(retrieved['results/build/PureNumericDefault.lean'] == retrieved['results/source-snapshot/lemmas/E1052H3Ced9/remaining/PureNumericDefault.lean'], 'foundation build source')
        require(retrieved['results/build/E1052RecoveryContractsRow739.lean'] == retrieved['results/source-snapshot/' + guard_path], 'explicit guard build source')
        check_bytes(retrieved['results/verifier-source.py'], result['verifier_source'], 'executing verifier copy')
        require(sha(retrieved['results/verifier-source.py']) == VERIFIER and len(retrieved['results/verifier-source.py']) == 31982, 'reviewed verifier pin')
        sdk_raw = retrieved['results/sdk-objects.json']; sdk = json.loads(sdk_raw)
        check_bytes(sdk_raw, result['sdk_inventory'], 'full SDK inventory')
        require(len(sdk) == result['sdk_inventory']['object_count'] == 7496, 'SDK inventory count')
        for name, pin in sdk.items():
            safe_path(name)
            require(type(pin['bytes']) is int and pin['bytes'] >= 0 and re.fullmatch('[0-9a-f]{64}', pin['sha256']), 'SDK inventory entry')
        for name, digest in BINARIES.items():
            require(sdk['bin/' + name]['sha256'] == digest, 'SDK inventory binary pin')
        request = json.loads(retrieved['setup/request.json'])
        require(sha(retrieved['setup/request.json']) == '880f59b77427eca9131d3ece24feb45c181756d1483cab773e6a0fb81f540e79', 'Pinned request bytes')
        require(request['source_commit'] == SOURCE and request['construction_audit_sha256'] == AUDIT
                and request['verifier_sha256'] == VERIFIER and request['rows'] == [737, 739, 740]
                and request['lean_archive_sha256'] == ARCHIVE and request['lean_binary_sha256'] == BINARIES['lean']
                and request['leanchecker_binary_sha256'] == BINARIES['leanchecker'], 'workflow request pins')
        require(retrieved['setup/runtime.exit'] == b'0\n' and retrieved['setup/lean-version.txt'].decode().strip() == VERSION, 'setup runtime outcome')
        # Archive text-only non-exported evidence. Native objects remain in the authenticated hosted ZIP.
        for name, data in retrieved.items():
            if name.startswith('setup/') or name.startswith('results/source-snapshot/') or name in {
                'results/sdk-objects.json', 'results/verifier-source.py',
                'results/build/PureNumericDefault.lean', 'results/build/E1052RecoveryContractsRow739.lean'}:
                data.decode('utf-8')
                dest = packet / 'artifact-text' / name; dest.parent.mkdir(parents=True, exist_ok=True); dest.write_bytes(data)
    audit_report = {
        'status': 'PASS', 'session_id': 'sess-20261214-0600-3beb', 'row': 739,
        'audited_at': datetime.now(timezone.utc).isoformat(), 'method': 'Read-only ZIP/log byte authentication; no Lean command executed.',
        'run_id': run['id'], 'attempt': ATTEMPT, 'job_id': job['id'], 'workflow_head': CONTROLS, 'source_commit': SOURCE,
        'observed_batch_run_status': run['status'], 'observed_batch_run_conclusion': run['conclusion'],
        'scope_of_success': 'This completed row job and its exact native contracts; other matrix jobs retain their actual independent status.',
        'artifact_id': artifact['id'], 'artifact_name': artifact['name'], 'zip': binding(zip_bytes),
        'api_digest_matches': True, 'members': len(members), 'uncompressed_bytes': sum(x['bytes'] for x in members.values()),
        'all_member_crc_and_size_checks_pass': True, 'all_member_sha256_recorded': True,
        'safe_unique_members': True, 'reconstructed_export_files': len(exports), 'reconstructed_chunks': len(events['E1052_TEXT']),
        'all_exported_text_bytes_equal_zip_members': True, 'all_native_stage_receipts_streams_reservations_match': True,
        'expected_counts': COUNTS, 'all_native_commands_exit_zero': True, 'all_native_stderr_empty': True,
        'all_native_stops_and_monitor_errors_null': True, 'maximum_seconds': max(x['elapsed_seconds'] for x in result['stages']),
        'maximum_process_tree_rss_kib': max(x['max_sampled_process_tree_rss_kib'] for x in result['stages']),
        'native_project_object_bytes_independently_retrieved_and_hashed': len(object_bindings),
        'bound_source_bytes_independently_retrieved_and_hashed': len(source_bindings),
        'all_native_object_bytes_match_sealed_manifest': True, 'no_unbound_native_objects_or_sidecars': True,
        'all_input_snapshots_match_git_blob_and_sha256_pins': True,
        'verifier_source': binding(retrieved['results/verifier-source.py']), 'original_contract': result['original_contract'],
        'named_axioms': actual_axioms, 'sdk_inventory': dict(binding(sdk_raw), object_count=len(sdk)),
        'sdk_before_after_scope': 'The downloaded ZIP contains the complete 7496-entry SDK inventory, which was independently hashed here. The authenticated native verifier reports identical SDK inventory before and after all checks. SDK object bytes and the official release archive are not present in the ZIP and were not independently re-downloaded in this supplemental audit.',
        'sdk_archive_and_binary_scope': 'The pinned, reviewed native producer checked the official archive digest/size and binary digests; this audit verifies the producer source, request, command reports, and complete SDK manifest, not a second local SDK installation.',
        'proof_scope': 'Only original row739 position/accepted/closed contracts. Whole H3 and the upstream theorem are not claimed proved by this packet.',
        'retention_scope': 'Git packet retains all reconstructed text, setup data, source snapshots, verifier, full SDK inventory, member hashes/CRC, source/object bindings, and authentication code. Native .olean bytes and ZIP bytes remain in the independently downloaded local file and hosted artifact; no native binary is embedded in this Git text packet.',
        'prior_failure_scope': 'Earlier row631 local aggregate replay signal-9 remains a distinct historical incomplete run. This row739 supplemental audit does not relabel it.',
        'authenticated_final_result': binding(exports['final-result.json']), 'raw_job_log': binding(raw),
        'authentication_script': binding(Path(__file__).read_bytes())}
    write_json(packet / 'zip-authentication.json', audit_report)
    write_json(packet / 'zip-member-inventory.json', members)
    write_json(packet / 'native-object-bindings.json', object_bindings)
    write_json(packet / 'source-bindings.json', source_bindings)
    write_json(packet / 'native-stage-bindings.json', stage_bindings)
    for name in ('raw-job.log', 'raw-job-log-binding.json', 'run-api.json', 'job-api.json', 'artifact-api.json',
                 'log-reconstructed-manifest.json', 'text-verification-summary.json', 'authenticate_artifact.py', 'execution-identity.json'):
        (packet / name).write_bytes((HERE / name).read_bytes())
    print(json.dumps({k: audit_report[k] for k in ('status', 'row', 'artifact_id', 'members', 'uncompressed_bytes',
                      'reconstructed_export_files', 'native_project_object_bytes_independently_retrieved_and_hashed',
                      'bound_source_bytes_independently_retrieved_and_hashed', 'maximum_seconds', 'maximum_process_tree_rss_kib')}, sort_keys=True))


if __name__ == '__main__':
    main()
