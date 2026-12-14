#!/usr/bin/env python3
"""Read-only independent review of two actual conditional-prefix gates.

Refresh download.private.json using the GitHub artifact API if its URLs expire.
The artifact identities and fresh log bindings are in public log-auth.json.
No Lean process, ref mutation, peer-file write, or proof verdict synthesis occurs.
"""
import hashlib
import io
import json
import re
import stat
import tarfile
import urllib.request
import zipfile
from pathlib import Path, PurePosixPath

HERE = Path(__file__).resolve().parent
ROOT_REVIEW = HERE.parent / 'prefix-actual-review-b3e8'
AUTH = json.loads((HERE / 'log-auth.json').read_bytes())
CONFIG = json.loads((HERE / 'download.private.json').read_bytes())
SESSION = 'sess-20261214-0606-b3e8'
HEAD = 'ab2c89cdaefefead0c0eb674a718757d1d0bbbfa'
TYPE = 'OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
PINS = {
    'base': {
        'modules': ['H3ConditionalSuffixB3e8', 'ConditionalSuffixContractB3e8'],
        'source_blobs': ['b352d97aa02d75ed5c4022551438035499c3a7bb', '09c98bf74eb7df515b1f5da9b7e8babd8bd2ed45'],
        'driver': '534a46e45bcab40a9ec9b314ae993fbe7c36b696',
        'manifest': 'eccb058cb97b6c473863e37fbc095b40173fe5b3',
        'workflow': '123092e78b0ee74caa3410f5ca71975a6061c3cc',
        'prefix_bytes': 485623, 'commands': 11, 'members': 82, 'texts': 79,
        'status': 'CONDITIONAL_PREFIX_VERIFIED',
    },
    'pruned': {
        'modules': ['H3PrunedConditionalB3e8', 'PrunedConditionalContractB3e8'],
        'source_blobs': ['e09a5604247a01fb247f96556a6fc6f68c1eef11', '858ab6ab7e467a9ce0ab5ee1297f9511d88a45e7'],
        'driver': '7b841735ab9a24d6ff4cd943e0330eb369cf82c3',
        'manifest': '61bb40023e9cb152f412a7de971c3e99aa3fc452',
        'workflow': 'f21178d58e5db92c10d89d04e079b4e2909c269b',
        'prefix_bytes': 465215, 'commands': 13, 'members': 99, 'texts': 96,
        'status': 'PRUNED_CONDITIONAL_PREFIX_VERIFIED',
    },
}

def meta(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

def bound(b, rec, label):
    actual = meta(b)
    for k in ['bytes', 'sha256', 'git_blob']:
        if k in rec:
            assert actual[k] == rec[k], (label, k, actual[k], rec[k])

def safe_path(name):
    p = PurePosixPath(name)
    assert not p.is_absolute() and '..' not in p.parts and '\\' not in name, name

results = []
for cfg in CONFIG:
    variant = cfg['variant']
    pin = PINS[variant]
    auth = AUTH['variants'][variant]
    assert auth['head'] == HEAD and auth['attempt'] == 1 and auth['event'] == 'push'
    assert auth['conclusion'] == 'success' and auth['artifact']['id'] == cfg['artifact_id']
    assert auth['artifact']['digest'] == 'sha256:' + cfg['sha256']
    assert auth['artifact']['size_in_bytes'] == cfg['bytes']
    with urllib.request.urlopen(cfg['url'], timeout=60) as response:
        archive_bytes = response.read()
    bound(archive_bytes, cfg, 'actual API artifact ' + variant)
    files = {}
    inventory = {}
    with zipfile.ZipFile(io.BytesIO(archive_bytes)) as archive:
        names = [m.filename for m in archive.infolist()]
        assert len(names) == len(set(names))
        for m in archive.infolist():
            safe_path(m.filename)
            assert not stat.S_ISLNK(m.external_attr >> 16)
            if m.is_dir():
                continue
            b = archive.read(m)  # verifies ZIP CRC32 as well
            assert len(b) == m.file_size
            files[m.filename] = b
            inventory[m.filename] = {'path': m.filename, 'bytes': len(b),
                                     'sha256': meta(b)['sha256'], 'crc32': m.CRC}
    assert len(files) == pin['members']
    previous = json.loads((ROOT_REVIEW / variant / 'archive-inventory.json').read_bytes())
    assert inventory == {r['path']: r for r in previous}
    text_count = 0
    for path, b in files.items():
        try:
            text = b.decode('utf-8')
        except UnicodeDecodeError:
            continue
        if '\0' in text:
            continue
        assert (ROOT_REVIEW / variant / 'text' / path).read_bytes() == b, path
        text_count += 1
    assert text_count == pin['texts']
    for path, record in auth['textIndex'].items():
        bound(files[path], record, 'fresh log payload ' + path)

    get = lambda p: json.loads(files[p])
    status, manifest, binding = (get(p) for p in ['status.json', 'gate-manifest.json', 'source-binding.json'])
    assert status['status'] == pin['status'] and status['session_id'] == SESSION
    assert binding['harness_commit'] == HEAD and binding['session_id'] == SESSION
    assert int(binding['github_run_id']) == cfg['run'] == auth['run_id']
    assert binding['github_run_attempt'] == '1'
    assert binding['github_workflow_ref'] == 'tharunekam/math-work/' + auth['workflow'] + '@refs/heads/swarm/problem-Erdos1052.erdos_1052'
    for name, key in [('check.py', 'driver'), ('gate-manifest.json', 'manifest'), ('workflow.yml', 'workflow')]:
        assert meta(files[name])['git_blob'] == pin[key], (name, variant)
    for key, path in [('commands_sha256_at_acceptance', 'commands.json'),
                      ('source_binding_sha256', 'source-binding.json'),
                      ('source_transform_sha256', 'source-transform.json'),
                      ('literal_contract_source_sha256', 'literal-contract-source.json'),
                      ('dependency_pins_sha256', 'dependency-pins.json'),
                      ('native_imports_sha256', 'native-imports.json'),
                      ('memory_policy_sha256', 'memory-policy.json')]:
        assert meta(files[path])['sha256'] == status[key], key
    assert status['compiled_prefix_bytes'] == pin['prefix_bytes']
    assert status['canonical_H3_type'] == manifest['required_type'] == TYPE
    for key in ['all_row_premises_remain_explicit', 'conditional_prefix_compiled',
                'conditional_prefix_kernel_replayed', 'exact_RowsClosed_definition_checked',
                'exact_registered_conditional_contract_checked', 'single_thread',
                'strict_warning_check', 'synchronous_elaboration']:
        assert status[key] is True, key
    assert status['original_mode_row_obligations'] == status['original_literal_values'] == 922
    assert status['original_literal_table_equalities'] == 24
    assert status['original_rows'] == {'ordinary': 849, 'six_holes': 73}
    assert status['concrete_row_closures_supplied'] == 0
    assert status['full_H3_proof'] is False and status['stock_verdict'] is None
    assert get('compiler-archive.json')['bytes'] == 570405234
    assert get('compiler-archive.json')['sha256'] == '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235'
    assert get('executables.json')['lean']['sha256'] == 'e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550'
    assert get('executables.json')['leanchecker']['sha256'] == '84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0'
    assert b'4.33.1' in files['lean-version.stdout']
    assert binding['upstream_commit'] == manifest['upstream_commit'] == 'c73ac2880df97f53198524ada47b44565d33a98e'
    assert binding['formal_commit'] == get('dependency-pins.json')['formal_commit'] == '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
    assert get('dependency-pins.json')['mathlib_commit'] == manifest['mathlib_commit'] == '0df444a360eaa60ab8c11dca51a86af692955474'
    assert get('memory-policy.json')['explicit_Lean_M_option'] is None

    commands = get('commands.json')
    assert len(commands) == pin['commands'] == auth['command_count']
    assert len({c['name'] for c in commands}) == len(commands)
    by_name = {c['name']: c for c in commands}
    maximum_rss_kib = 0
    for command in commands:
        assert command['exit_code'] == 0
        assert 0 < command['elapsed_seconds'] < command['timeout_seconds'] + 35
        for stream in ['stdout', 'stderr', 'resources']:
            r = command[stream]
            bound(files[PurePosixPath(r['path']).name], r, command['name'] + ':' + stream)
        resources = files[PurePosixPath(command['resources']['path']).name].decode()
        assert re.search(r'^\s*Exit status: 0\s*$', resources, re.M)
        assert f"timeout --kill-after=30s {command['timeout_seconds']}s " in resources
        m = re.search(r'Maximum resident set size \(kbytes\): (\d+)', resources)
        assert m
        maximum_rss_kib = max(maximum_rss_kib, int(m.group(1)))

    objects = get('module-objects.json')
    assert manifest['compile_order'] == pin['modules']
    audit_names = []
    for module, git_blob in zip(pin['modules'], pin['source_blobs']):
        record = objects[module]
        source = files['modules/' + module + '.lean']
        assert meta(source)['git_blob'] == git_blob
        assert source == files['generated/' + module + '.lean']
        bound(source, record['source'], module + ' source')
        bound(source, manifest['package_files'][module + '.lean'], module + ' package')
        assert record['strict_compile_passed'] and record['kernel_replay_passed']
        assert len(record['objects']) == 1
        for rec in record['objects']:
            bound(files['modules/' + PurePosixPath(rec['path']).name], rec, module + ' object')
        compile_cmd = by_name['compile-' + module]
        assert compile_cmd['argv'][:6] == ['lean', '-j1', '-DElab.async=false', '-DwarningAsError=true', '--json', '-o']
        assert len(compile_cmd['argv']) == 8 and compile_cmd['timeout_seconds'] == 1200
        assert not any(a.startswith('-M') for a in compile_cmd['argv'])
        assert compile_cmd['argv'][-1] == record['source']['path']
        assert compile_cmd['argv'][-2] == record['objects'][0]['path']
        kernel_cmd = by_name['kernel-' + module]
        assert kernel_cmd['argv'] == ['leanchecker', '-v', module] and kernel_cmd['timeout_seconds'] == 1200
        assert files['compile-' + module + '.stderr'] == files['kernel-' + module + '.stderr'] == b''
        assert 'replaying ' + module in files['kernel-' + module + '.stdout'].decode().splitlines()
        found = []
        for line in files['compile-' + module + '.stdout'].decode().splitlines():
            event = json.loads(line)
            assert event['severity'] == 'information'
            m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", event['data'], re.S)
            assert m
            name = m.group(1)
            axioms = {a.strip() for a in (m.group(2) or '').split(',') if a.strip()}
            assert axioms <= ALLOWED
            assert source.decode().splitlines()[event['pos']['line'] - 1].strip() == '#print axioms ' + name
            recorded = next(a for a in status['axiom_audits'] if a['name'] == name)
            assert recorded['module'] == module and recorded['source_line'] == event['pos']['line']
            assert set(recorded['axioms']) == axioms
            if name.endswith('_literal') or name.endswith('.original_row_counts'):
                assert not axioms
            found.append(name)
        assert found == manifest['required_axiom_reports'][module]
        audit_names.extend(found)
    assert len(audit_names) == len(set(audit_names)) == len(status['axiom_audits']) == 32

    original = files['inherited-H3Prefix0366.lean']
    assert meta(original)['git_blob'] == '8f690ba8a34af414d2b38a0914639c00fdacd6bc'
    contract_source = files['modules/' + pin['modules'][1] + '.lean'].decode()
    tables = get('literal-contract-source.json')['tables']
    assert len(tables) == 24 and sum(t['length'] for t in tables) == 922
    for table in tables:
        name = table['name']
        m = re.search(r'def ' + name + r'\s*:\s*List Nat\s*:=\s*(\[[^\]]*\])', original.decode())
        assert m
        literal = m.group(1)
        assert len(re.findall(r'0x[0-9a-fA-F]+', literal)) == table['length']
        # The source manifest hashes the list body, excluding its brackets.
        assert hashlib.sha256(literal[1:-1].encode()).hexdigest() == table['literal_body_sha256']
        statement = f'theorem {name}_literal :\n    _root_.WitegNumericInstructions.{name} = ({literal} : List Nat) := by\n  decide +kernel'
        assert statement in contract_source
    assert '_root_.WitegRejectedCover.RowsClosed →\n      _root_.' + TYPE + ' :=' in contract_source
    assert '@_root_.WitegRejectedCover.registered_of_rows' in contract_source
    assert '((∀ w ∈ _root_.WitegRejectedCover.ordinaryRows,\n      (_root_.WitegForest.searchMode w 53 .ordinary).unresolved = 0) ∧\n     (∀ w ∈ _root_.WitegRejectedCover.sixHoleRows,\n      (_root_.WitegForest.searchMode w 53 .sixHoles).unresolved = 0)) := rfl' in contract_source

    native = {}
    with tarfile.open(fileobj=io.BytesIO(files['native-imports.tar.gz']), mode='r:gz') as archive:
        for member in archive.getmembers():
            safe_path(member.name)
            assert not member.issym() and not member.islnk()
            if member.isdir():
                continue
            assert member.isfile() and member.name not in native
            b = archive.extractfile(member).read()
            assert len(b) == member.size
            native[member.name] = b
    assert len(native) == len(get('native-imports.json')) == 24
    for rec in get('native-imports.json'):
        matches = [b for name, b in native.items() if PurePosixPath(name).name == PurePosixPath(rec['path']).name]
        assert len(matches) == 1
        bound(matches[0], rec, 'nested native import')
    prior_native = json.loads((ROOT_REVIEW / variant / 'native-archive-inventory.json').read_bytes())
    assert {name: {'path': name, 'bytes': len(b), 'sha256': meta(b)['sha256']} for name, b in native.items()} == {r['path']: r for r in prior_native}
    staged = get('staged-canonical-sources.json')
    for rec in staged:
        b = files['canonical-sources/' + PurePosixPath(rec['path']).name]
        bound(b, rec, 'canonical staged source')
        assert any(r['sha256'] == meta(b)['sha256'] for r in binding['canonical_inputs'])

    if variant == 'pruned':
        transform = get('source-transform.json')
        prefix = files['modules/' + pin['modules'][0] + '.lean']
        reconstructed = prefix
        for removal in reversed(transform['removals']):
            fragment = removal['removed_text'].encode()
            bound(fragment, removal, 'pruning removed declaration')
            pos = removal['candidate_byte_position_at_removal']
            reconstructed = reconstructed[:pos] + fragment + reconstructed[pos:]
        assert reconstructed == files['generated/H3ConditionalSuffixB3e8.lean']
        assert meta(reconstructed)['git_blob'] == PINS['base']['source_blobs'][0]
        assert transform['removed_declarations'] == 40 and transform['bytes_removed'] == 20408
        assert status['independent_pruned_variant_compile_and_replay'] is True
        assert binding['pruning_byte_inverse_verified'] is True
    result = {
        'variant': variant, 'run_id': cfg['run'], 'job_id': auth['job_id'], 'head': HEAD,
        'artifact': {'id': cfg['artifact_id'], **meta(archive_bytes)},
        'members_rehashed': len(files), 'nested_native_inputs_rehashed': len(native),
        'compiled_objects_rehashed': 2, 'text_files_reconciled': text_count,
        'fresh_log_chunks': auth['chunk_index']['part_count'], 'fresh_log_text_files': len(auth['textIndex']),
        'commands': len(commands), 'raw_streams': len(commands) * 3, 'strict_compiles': 2, 'kernel_replays': 2,
        'named_axiom_reports': len(audit_names), 'original_literal_tables': 24, 'original_literal_values': 922,
        'prefix_bytes': pin['prefix_bytes'], 'maximum_command_RSS_kib': maximum_rss_kib,
        'original_conditional_H3_and_RowsClosed_contracts': True,
        'exact_prelaunch_reviewed_source_and_control_blobs': True,
        'no_artifact_ZIP_copy_written': True, 'concrete_row_closures_supplied': 0,
        'full_H3_proof': False, 'stock_verdict': None,
    }
    results.append(result)
    print(json.dumps(result), flush=True)

report = {'schema': 'e1052-prefix-independent-actual-review-v1', 'session_id': SESSION,
          'reviewer': '/root/audit_prs', 'status': 'BOTH_ACTUAL_CONDITIONAL_PREFIX_GATES_AUTHENTICATED',
          'variants': results, 'new_Lean_jobs': 0, 'ref_writes': 0,
          'runtime_binary_limit': 'Official archive and executable receipts are authenticated; this review does not redownload the full compiler archive or every Mathlib object.',
          'source_review': {'documented_contracts': '7956997a54dfaf170ee4edac9c92ba2ccd074c7a',
                            'corrected_pruning': '767daab375ff45e23b3e220d629c7a70449ffef4'},
          'earlier_failed_run': 'The earlier base contract module-docstring failure is not reclassified; these separate runs use the reviewed documented source.',
          'full_H3_proof': False, 'stock_verdict': None}
(HERE / 'review.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print('PASS independent actual conditional-prefix review', flush=True)
