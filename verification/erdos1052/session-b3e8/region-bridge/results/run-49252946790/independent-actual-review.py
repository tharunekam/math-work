#!/usr/bin/env python3
"""Independent complete regional gate artifact review; no new Lean execution."""
import hashlib
import io
import json
import re
import stat
import sys
import tarfile
import urllib.request
import zipfile
from pathlib import Path, PurePosixPath

HERE = Path(__file__).resolve().parent
AUTH = json.loads((HERE / 'log-auth.json').read_bytes())
PINS = {'H3ConditionalSuffixB3e8': 'b352d97aa02d75ed5c4022551438035499c3a7bb',
        'RegionBridgeB3e8': '610f58cae0e82af432fadf4b4262845656d07f88',
        'RegionBridgeTypeGuardB3e8': '1dacf690a2176a6b070c909839d995c49c06f751'}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def meta(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

def bound(b, rec, label):
    actual = meta(b)
    for key in ['bytes', 'sha256', 'git_blob']:
        if key in rec:
            assert actual[key] == rec[key], (label, key)

def safe(name):
    p = PurePosixPath(name)
    assert not p.is_absolute() and '..' not in p.parts and '\\' not in name

assert AUTH['run_id'] == 49252946790 and AUTH['job_id'] == 151527344980
assert AUTH['head'] == '47778492e197718d5de894c722dbc5f36d6c8190'
assert AUTH['attempt'] == 1 and AUTH['event'] == 'push' and AUTH['conclusion'] == 'success'
assert AUTH['artifact']['id'] == 16733619355
if len(sys.argv) == 2:
    archive_bytes = Path(sys.argv[1]).read_bytes()
else:
    url = json.loads((HERE / 'download.private.json').read_bytes())['url']
    with urllib.request.urlopen(url, timeout=60) as response:
        archive_bytes = response.read()
bound(archive_bytes, {'bytes': AUTH['artifact']['size_in_bytes'],
                     'sha256': AUTH['artifact']['digest'].removeprefix('sha256:')}, 'actual API artifact')
assert len(archive_bytes) == 17794524
files, inventory = {}, []
with zipfile.ZipFile(io.BytesIO(archive_bytes)) as archive:
    members = archive.infolist()
    assert len({m.filename for m in members}) == len(members)
    for member in members:
        safe(member.filename)
        assert not stat.S_ISLNK(member.external_attr >> 16)
        if member.is_dir():
            continue
        data = archive.read(member)
        assert len(data) == member.file_size
        files[member.filename] = data
        inventory.append({'path': member.filename, 'crc32': member.CRC, **meta(data)})
for path, record in AUTH['textIndex'].items():
    bound(files[path], record, 'fresh full log payload ' + path)
get = lambda path: json.loads(files[path])
status, manifest, binding = (get(p) for p in ['status.json', 'gate-manifest.json', 'source-binding.json'])
assert meta(files['check.py'])['git_blob'] == 'c131578bb62cba0d0c7e6b6154eeeffa62a68d7c'
assert meta(files['gate-manifest.json'])['git_blob'] == 'ca08aff41f6b9a18152245dc824df9f9adf9ee02'
assert meta(files['workflow.yml'])['git_blob'] == '6a3d6ced1abc9f2da9809b2844ef86432ef48645'
assert status['status'] == 'REGIONAL_BRIDGE_CONDITIONAL_VERIFIED'
assert binding['harness_commit'] == AUTH['head'] and int(binding['github_run_id']) == AUTH['run_id']
assert binding['github_run_attempt'] == '1'
assert binding['github_workflow_ref'] == 'tharunekam/math-work/' + AUTH['workflow'] + '@refs/heads/swarm/problem-Erdos1052.erdos_1052'
for field, path in [('commands_sha256_at_acceptance', 'commands.json'),
                    ('source_binding_sha256', 'source-binding.json'), ('guard_source_sha256', 'guard-source.json'),
                    ('dependency_pins_sha256', 'dependency-pins.json'), ('native_imports_sha256', 'native-imports.json'),
                    ('memory_policy_sha256', 'memory-policy.json')]:
    assert status[field] == meta(files[path])['sha256']
for field, path in [('driver_sha256', 'check.py'), ('gate_manifest_sha256', 'gate-manifest.json'), ('workflow_sha256', 'workflow.yml')]:
    assert binding[field] == meta(files[path])['sha256']
assert status['concrete_row_closures_supplied'] == 0 and status['full_H3_proof'] is False and status['stock_verdict'] is None
for field in ['all_regional_row_premises_remain_explicit', 'both_original_inline_regional_H3_contracts_checked',
              'canonical_H3_definition_checked', 'expanded_rejection_premise_checked', 'pointwise_row_cover_checked',
              'conditional_prefix_compiled', 'conditional_prefix_kernel_replayed', 'regional_bridge_compiled',
              'regional_bridge_kernel_replayed', 'type_guard_compiled', 'type_guard_kernel_replayed',
              'single_thread', 'strict_warning_check', 'synchronous_elaboration']:
    assert status[field] is True
assert status['bridge_declarations_audited'] == 5 and status['independent_guard_theorems'] == 6
assert status['original_mode_row_obligations_in_exact_prefix'] == 922
assert status['compiled_prefix_bytes'] == 485623
assert manifest['compile_order'] == list(PINS)
assert get('memory-policy.json')['explicit_Lean_M_option'] is None
assert get('compiler-archive.json')['sha256'] == '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235'
assert get('compiler-archive.json')['bytes'] == 570405234
assert get('executables.json')['lean']['sha256'] == 'e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550'
assert get('executables.json')['leanchecker']['sha256'] == '84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0'
assert b'4.33.1' in files['lean-version.stdout']
assert binding['upstream_commit'] == 'c73ac2880df97f53198524ada47b44565d33a98e'
assert get('dependency-pins.json')['formal_commit'] == '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert get('dependency-pins.json')['mathlib_commit'] == '0df444a360eaa60ab8c11dca51a86af692955474'

commands = get('commands.json')
assert len(commands) == AUTH['command_count'] == 13
assert len({c['name'] for c in commands}) == 13
by_name = {c['name']: c for c in commands}
maximum_rss_kib = 0
for command in commands:
    assert command['exit_code'] == 0 and 0 < command['elapsed_seconds'] < command['timeout_seconds'] + 35
    for stream in ['stdout', 'stderr', 'resources']:
        record = command[stream]
        bound(files[PurePosixPath(record['path']).name], record, command['name'] + ':' + stream)
    resources = files[PurePosixPath(command['resources']['path']).name].decode()
    assert re.search(r'^\s*Exit status: 0\s*$', resources, re.M)
    assert f"timeout --kill-after=30s {command['timeout_seconds']}s " in resources
    m = re.search(r'Maximum resident set size \(kbytes\): (\d+)', resources)
    assert m
    maximum_rss_kib = max(maximum_rss_kib, int(m.group(1)))

objects = get('module-objects.json')
all_audits = []
proof_commands = []
for module, source_blob in PINS.items():
    source = files['modules/' + module + '.lean']
    assert meta(source)['git_blob'] == source_blob
    bound(source, manifest['package_files'][module + '.lean'], 'exact event source')
    record = objects[module]
    bound(source, record['source'], 'exact actual compiled source')
    assert record['strict_compile_passed'] and record['kernel_replay_passed']
    assert len(record['objects']) == 1
    bound(files['modules/' + module + '.olean'], record['objects'][0], 'actual compiled object')
    assert record['objects'][0] in status['objects']
    compile_cmd = by_name['compile-' + module]
    assert compile_cmd['argv'] == ['lean', '-j1', '-DElab.async=false', '-DwarningAsError=true', '--json',
                                  '-o', record['objects'][0]['path'], record['source']['path']]
    assert compile_cmd['timeout_seconds'] == 1200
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
        axioms = sorted(a.strip() for a in (m.group(2) or '').split(',') if a.strip())
        assert set(axioms) <= ALLOWED
        line_no = event['pos']['line']
        assert source.decode().splitlines()[line_no - 1].strip() == '#print axioms ' + name
        all_audits.append({'axioms': axioms, 'module': module, 'name': name,
                           'report': ' '.join(event['data'].split()), 'source_line': line_no})
        found.append(name)
    assert found == manifest['required_axiom_reports'][module]
    proof_commands.append({'module': module, 'compile_seconds': compile_cmd['elapsed_seconds'],
                           'kernel_seconds': kernel_cmd['elapsed_seconds'], 'source': meta(source)})
assert all_audits == status['axiom_audits'] and len(all_audits) == 16
assert len(status['objects']) == 3

canonical = files['canonical-parent.lean']
assert meta(canonical)['git_blob'] == '462eef694d7f0a3cfb9cfe1665bcb5d54a38f66a'
bound(canonical, manifest['canonical_parent_binding'], 'canonical parent')
assert meta(files['build_guard.py'])['git_blob'] == '601d3ab0afe4d9f7f5e4434a29af6bb58f8953ae'
builder = {'__name__': 'independent_readonly_regional_builder'}
exec(compile(files['build_guard.py'], '<already source-reviewed regional guard builder>', 'exec'), builder)
guard, derived = builder['generate'](canonical, files['modules/RegionBridgeB3e8.lean'])
assert guard == files['modules/RegionBridgeTypeGuardB3e8.lean'] == files['generated/RegionBridgeTypeGuardB3e8.lean']
assert derived == get('guard-source.json')
body = re.search(r'def H3 : Prop := ([\s\S]*?)\n\n/--', canonical.decode()).group(1)
regional = body.replace('∀ n w z s : ℕ, ', '∀ n w z s : ℕ, region w → ', 1)
assert guard.decode().count('(' + body + ') := rfl') == 1
assert guard.decode().count(regional) == files['modules/RegionBridgeB3e8.lean'].decode().count(regional) == 2
assert status['canonical_H3_type'] == derived['canonical_type'] == manifest['required_type']

native = {}
with tarfile.open(fileobj=io.BytesIO(files['native-imports.tar.gz']), mode='r:gz') as archive:
    for member in archive.getmembers():
        safe(member.name)
        assert not member.issym() and not member.islnk()
        if member.isdir():
            continue
        assert member.isfile() and member.name not in native
        data = archive.extractfile(member).read()
        assert len(data) == member.size
        native[member.name] = data
assert len(native) == len(get('native-imports.json')) == 24
for record in get('native-imports.json'):
    matches = [b for name, b in native.items() if PurePosixPath(name).name == PurePosixPath(record['path']).name]
    assert len(matches) == 1
    bound(matches[0], record, 'nested native canonical import')
for record in get('staged-canonical-sources.json'):
    data = files['canonical-sources/' + PurePosixPath(record['path']).name]
    bound(data, record, 'canonical staged source')
    assert any(meta(data)['sha256'] == r['sha256'] for r in binding['canonical_inputs'])
transport = get('evidence-transport.json')
assert transport['file_count'] == len(transport['files']) == 72
assert transport['validated_command_streams'] == 39
for path, record in transport['files'].items():
    bound(files[path], record, 'transport file index ' + path)
assert get('evidence-chunk-index.json') == AUTH['chunk_index']

report = {
    'schema': 'e1052-region-independent-actual-review-v1', 'session_id': 'sess-20261214-0606-b3e8',
    'reviewer': '/root/audit_prs', 'status': 'ACTUAL_REGIONAL_BRIDGE_AND_EXACT_CANONICAL_GUARDS_AUTHENTICATED',
    'run_id': AUTH['run_id'], 'job_id': AUTH['job_id'], 'head': AUTH['head'],
    'artifact': {'id': AUTH['artifact']['id'], **meta(archive_bytes)},
    'archive_members_rehashed': len(files), 'nested_native_imports_rehashed': 24, 'compiled_objects_rehashed': 3,
    'fresh_log_chunks': 11, 'envelope_bytes': 2195254, 'indexed_text_files': 72, 'transport_metadata_files': 1,
    'commands': 13, 'raw_streams': 39, 'strict_compiles': 3, 'independent_kernel_replays': 3,
    'exact_source_position_allowed_axiom_reports': 16, 'proof_commands': proof_commands,
    'all_five_bridge_declarations_and_six_guards_verified': True,
    'literal_canonical_H3_definition_and_both_regional_targets_match': True,
    'maximum_command_RSS_kib': maximum_rss_kib,
    'source_review': '7616cb8eca7ad494ba66b5b77fd9a3bc4ef08ca5',
    'gate_review': '520701b10ca9e232cdfd7c36d25cbdeab3e98823',
    'log_BOM_note': AUTH['log_parser_note'],
    'audit_report_normalization': 'Whitespace collapsed only in derived report text, matching the reviewed gate; raw compiler JSON bytes and hashes remain unchanged.',
    'compiler_archive_redownloaded_by_this_reviewer': False,
    'new_Lean_jobs': 0, 'ref_writes': 0, 'concrete_row_closures_supplied': 0,
    'full_H3_proof': False, 'stock_verdict': None,
}
(HERE / 'archive-inventory.json').write_text(json.dumps(inventory, indent=2, sort_keys=True) + '\n')
(HERE / 'native-inventory.json').write_text(json.dumps([{'path': p, **meta(b)} for p, b in native.items()], indent=2, sort_keys=True) + '\n')
(HERE / 'review.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps(report, indent=2, sort_keys=True))
