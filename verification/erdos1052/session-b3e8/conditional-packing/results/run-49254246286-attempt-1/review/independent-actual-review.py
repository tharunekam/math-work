#!/usr/bin/env python3
"""Authenticate the actual integrated conditional-prefix artifact, without Lean."""
import hashlib
import io
import json
import re
import shutil
import stat
import sys
import tarfile
import urllib.request
import zipfile
from pathlib import Path, PurePosixPath

HERE = Path(__file__).resolve().parent
AUTH = json.loads((HERE / 'log-auth.json').read_bytes())
SESSION = 'sess-20261214-0606-b3e8'
HEAD = '28f51d9f7de65c5f7b4b2e7177170cc018993653'
TYPE = 'OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3'
PINS = {'H3PrunedPackingB3e8': '65aad54fb775472b5aa1b0f8918bfb7a9ed43c28',
        'PrunedPackingContractB3e8': 'a61f289f601da7fbef2b14c895a424d27527adb3'}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def meta(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

def bound(b, record, label):
    actual = meta(b)
    for key in ['bytes', 'sha256', 'git_blob']:
        if key in record:
            assert actual[key] == record[key], (label, key, actual[key], record[key])

def safe(name):
    path = PurePosixPath(name)
    assert not path.is_absolute() and '..' not in path.parts and '\\' not in name

assert AUTH['run_id'] == 49254246286 and AUTH['job_id'] == 151531751150
assert AUTH['head'] == HEAD and AUTH['attempt'] == 1 and AUTH['event'] == 'push'
assert AUTH['conclusion'] == 'success' and AUTH['artifact']['id'] == 16735952212
if len(sys.argv) == 2:
    archive_bytes = Path(sys.argv[1]).read_bytes()
else:
    url = json.loads((HERE / 'download.private.json').read_bytes())['url']
    with urllib.request.urlopen(url, timeout=60) as response:
        archive_bytes = response.read()
bound(archive_bytes, {'bytes': 18852365, 'sha256': '7bf905297c99698e166892b99bc607d967b0c8d93c941eef190924e59562b986'}, 'actual ZIP')
assert len(archive_bytes) == AUTH['artifact']['size_in_bytes']
assert 'sha256:' + meta(archive_bytes)['sha256'] == AUTH['artifact']['digest']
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
    bound(files[path], record, 'fresh log payload ' + path)

get = lambda path: json.loads(files[path])
status, manifest, binding = (get(p) for p in ['status.json', 'gate-manifest.json', 'source-binding.json'])
assert meta(files['check.py'])['git_blob'] == 'f67a93e2e88ee67f0c745b3298909e60f694b14d'
assert meta(files['workflow.yml'])['git_blob'] == '5b09049c7e048a16854828c71dc77ebfc348a987'
assert meta(files['gate-manifest.json'])['git_blob'] == '64a4e3a7821a689bf47bff82978284a6ff168b5f'
assert status['status'] == 'PACKED_PRUNED_CONDITIONAL_PREFIX_VERIFIED'
assert status['session_id'] == binding['session_id'] == SESSION
assert binding['harness_commit'] == HEAD and binding['github_run_id'] == str(AUTH['run_id'])
assert binding['github_run_attempt'] == '1'
assert binding['github_workflow_ref'] == 'tharunekam/math-work/' + AUTH['workflow'] + '@refs/heads/swarm/problem-Erdos1052.erdos_1052'
for field, path in [('commands_sha256_at_acceptance', 'commands.json'),
                    ('source_binding_sha256', 'source-binding.json'), ('source_transform_sha256', 'source-transform.json'),
                    ('literal_contract_source_sha256', 'literal-contract-source.json'),
                    ('dependency_pins_sha256', 'dependency-pins.json'), ('native_imports_sha256', 'native-imports.json'),
                    ('memory_policy_sha256', 'memory-policy.json')]:
    assert status[field] == meta(files[path])['sha256']
for field, path in [('driver_sha256', 'check.py'), ('gate_manifest_sha256', 'gate-manifest.json'), ('workflow_sha256', 'workflow.yml')]:
    assert binding[field] == meta(files[path])['sha256']
for field in ['all_row_premises_remain_explicit', 'all_three_original_source_inverses_verified',
              'conditional_prefix_compiled', 'conditional_prefix_kernel_replayed', 'exact_RowsClosed_definition_checked',
              'exact_registered_conditional_contract_checked', 'independent_integrated_variant_compile_and_replay',
              'single_thread', 'strict_warning_check', 'synchronous_elaboration']:
    assert status[field] is True, field
assert status['compiled_prefix_bytes'] == 458717
assert status['source_budget'] == binding['source_budget']
assert status['source_budget']['headroom_bytes'] == 65571
assert status['source_budget']['saved_from_verified_pruned_bytes'] == 6498
assert status['source_budget']['source_limit_bytes'] == 524288
assert status['original_mode_row_obligations'] == status['original_literal_values'] == 922
assert status['original_literal_table_equalities'] == 24
assert status['original_rows'] == {'ordinary': 849, 'six_holes': 73}
assert status['concrete_row_closures_supplied'] == 0 and status['full_H3_proof'] is False and status['stock_verdict'] is None
assert status['canonical_H3_type'] == manifest['required_type'] == TYPE
assert manifest['compile_order'] == list(PINS)
assert get('memory-policy.json')['explicit_Lean_M_option'] is None
assert get('compiler-archive.json')['sha256'] == '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235'
assert get('compiler-archive.json')['bytes'] == 570405234
assert get('executables.json')['lean']['sha256'] == 'e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550'
assert get('executables.json')['leanchecker']['sha256'] == '84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0'
assert b'4.33.1' in files['lean-version.stdout']
assert binding['upstream_commit'] == 'c73ac2880df97f53198524ada47b44565d33a98e'
assert get('dependency-pins.json')['formal_commit'] == binding['formal_commit'] == '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert get('dependency-pins.json')['mathlib_commit'] == '0df444a360eaa60ab8c11dca51a86af692955474'
assert binding['baseline_commit'] == 'ab2c89cdaefefead0c0eb674a718757d1d0bbbfa'
assert binding['numeric_commit'] == '50ba659a9ca6530793c36d2f5a193553a975d32c'
assert binding['prefix_commit'] == '9065dd28374e9b0cb7c9455c510a7a0b0852a76c'

commands = get('commands.json')
assert len(commands) == AUTH['command_count'] == 12
assert len({c['name'] for c in commands}) == 12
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
    match = re.search(r'Maximum resident set size \(kbytes\): (\d+)', resources)
    assert match
    maximum_rss_kib = max(maximum_rss_kib, int(match.group(1)))

objects, all_audits, proof_commands = get('module-objects.json'), [], []
for module, source_blob in PINS.items():
    source = files['modules/' + module + '.lean']
    assert meta(source)['git_blob'] == source_blob
    assert source == files['generated/' + module + '.lean']
    bound(source, manifest['package_files'][module + '.lean'], 'exact event source')
    record = objects[module]
    bound(source, record['source'], 'actual compiled source')
    assert record['strict_compile_passed'] and record['kernel_replay_passed'] and len(record['objects']) == 1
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
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", event['data'], re.S)
        assert match
        name = match.group(1)
        axioms = sorted(a.strip() for a in (match.group(2) or '').split(',') if a.strip())
        assert set(axioms) <= ALLOWED
        line_no = event['pos']['line']
        assert source.decode().splitlines()[line_no - 1].strip() == '#print axioms ' + name
        if name.endswith('_literal') or name.endswith('.original_row_counts'):
            assert axioms == []
        all_audits.append({'axioms': axioms, 'module': module, 'name': name,
                           'report': ' '.join(event['data'].split()), 'source_line': line_no})
        found.append(name)
    assert found == manifest['required_axiom_reports'][module]
    proof_commands.append({'module': module, 'compile_seconds': compile_cmd['elapsed_seconds'],
                           'kernel_seconds': kernel_cmd['elapsed_seconds'], 'source': meta(source)})
assert all_audits == status['axiom_audits'] and len(all_audits) == len({a['name'] for a in all_audits}) == 32
assert len(status['objects']) == 2

# Reproduce both pure source builders from the exact artifact bytes, then check
# all source inverses independently of their implementation.
assert meta(files['generate.py'])['git_blob'] == '972506fbc7feec2e6fc323582c61b335e5646975'
assert meta(files['build_contract.py'])['git_blob'] == '17438d77b4b6b895309d69e859db60271d40bc3f'
raw = {}
for role, record in binding['generation_inputs'].items():
    data = files['generation-inputs/' + role + '-' + PurePosixPath(record['path']).name]
    bound(data, record, 'original generation input ' + role)
    bound(data, get('source-transform.json')['inputs'][role], 'transform input ' + role)
    raw[role] = data
assert len(raw) == 7
generator = {'__name__': 'independent_pure_source_builder'}
exec(compile(files['generate.py'], '<already source-reviewed pure generator>', 'exec'), generator)
source_b, derived = generator['build'](raw)
assert source_b == files['modules/H3PrunedPackingB3e8.lean']
assert derived == get('source-transform.json') == get('manifest.json') == get('generated/manifest.json')
builder = {'__name__': 'independent_original_literal_builder'}
exec(compile(files['build_contract.py'], '<already source-reviewed pure contract builder>', 'exec'), builder)
contract_b, literal_records, contract_names = builder['build'](raw['original'])
assert contract_b == files['modules/PrunedPackingContractB3e8.lean'] == files['PrunedPackingContractB3e8.lean']
assert contract_names == manifest['required_axiom_reports']['PrunedPackingContractB3e8']
assert literal_records == get('contract-source.json')['tables']
assert files['generated/contract-source.json'] == files['contract-source.json'] == files['generate-independent-contract.stdout']
assert files['inherited-H3Prefix0366.lean'] == raw['original']
text, old = source_b.decode(), raw['pruned'].decode()
old_start = old.index('/- Exact certificate-value factoring: sess-20261214-0606-b3e8.\n')
old_end = old.index('end E1052H3B3e8.NumericSuffix\n\n', old_start) + len('end E1052H3B3e8.NumericSuffix\n\n')
old_block = old[old_start:old_end]
new_start = text.index('/- Exact natural-number certificate representation: sess-20261214-0606-b3e8.\n')
new_end = text.index('end E1052H3B3e8.NumericPacking\n\n', new_start) + len('end E1052H3B3e8.NumericPacking\n\n')
new_block = text[new_start:new_end]
old_open, new_open = 'open E1052H3B3e8.NumericSuffix\n', 'open E1052H3B3e8.NumericPacking\n'
assert old.count(old_block) == text.count(new_block) == old.count(old_open) == text.count(new_open) == 1
assert re.findall(r'(?m)^def (\w+)', new_block) == ['unpack', 'd']
assert re.findall(r'(?m)^def (\w+)', old_block) == ['c' + str(i) for i in range(25)]
assert not re.search(r'(?m)^(?:import|set_option|axiom|unsafe|macro|elab)\b', new_block)
pattern = re.compile(r'(?m)^(def (ordinary\d+|sixHoles\d+) : List Nat := \[)([^\]]*)(\])')
names = [f'ordinary{i}' for i in range(22)] + ['sixHoles0', 'sixHoles1']
counts = [40] * 21 + [9, 40, 33]
tables, old_tables, originals = (list(pattern.finditer(t)) for t in [text, old, raw['original'].decode()])
assert [m[2] for m in tables] == [m[2] for m in old_tables] == [m[2] for m in originals] == names
normalize = lambda s: pattern.sub(lambda m: m[1] + '<body:' + m[2] + '>' + m[4], s)
assert normalize(text.replace(new_block, '').replace(new_open, '')) == normalize(old.replace(old_block, '').replace(old_open, ''))
assert 'NumericSuffix' not in text and not re.search(r'\bc(?:[0-9]|1[0-9]|2[0-4])\b', text)
dictionary_literals = re.findall(r'let z := \((0x[0-9a-f]+) >>>', new_block)
assert len(dictionary_literals) == 1
dictionary, entries = int(dictionary_literals[0], 16), []
for i in range(512):
    word = (dictionary // 2 ** (36 * i)) % 2 ** 36
    length, payload = word % 16, word // 16
    assert 1 <= length <= 8 and payload < 16 ** length
    entries.append(format(payload, '0' + str(length) + 'x'))
decoded_bodies, decoded_count = {}, 0
for actual, literal, count in zip(tables, originals, counts):
    expressions = actual[3].split(',')
    original_values = [int(x.strip(), 16) for x in literal[3].split(',')]
    assert len(expressions) == len(original_values) == count
    values = []
    for expression, expected in zip(expressions, original_values):
        match = re.fullmatch(r'd (0x[0-9a-f]+)', expression)
        assert match
        code, pieces = int(match[1], 16), []
        while code > 1:
            token, code = code % 512, code // 512
            pieces.append(entries[token])
        assert code == 1
        value = int(''.join(reversed(pieces)), 16)
        assert value == expected
        values.append(value)
        decoded_count += 1
    decoded_bodies[actual[2]] = ',\n'.join(hex(n) for n in values)
assert decoded_count == 922
old_bodies = {m[2]: m[3] for m in old_tables}
inverse_pruned = pattern.sub(lambda m: m[1] + old_bodies[m[2]] + m[4], text.replace(new_block, old_block).replace(new_open, old_open)).encode()
assert inverse_pruned == raw['pruned']
inverse_base = inverse_pruned
delta = json.loads(raw['pruning_delta'])
assert len(delta['removals']) == 40
for removal in reversed(delta['removals']):
    at = removal['candidate_byte_position_at_removal']
    removed = removal['removed_text'].encode()
    bound(removed, removal, 'exact removed source declaration')
    inverse_base = inverse_base[:at] + removed + inverse_base[at:]
assert inverse_base == raw['base']
inverse_original = pattern.sub(lambda m: m[1] + decoded_bodies[m[2]] + m[4], inverse_base.decode().replace(old_block, '').replace(old_open, '')).encode()
assert inverse_original == raw['original']
assert len(source_b) == 458717 and 524288 - len(source_b) == 65571
assert len(raw['pruned']) - len(source_b) == 6498 and len(raw['original']) - len(source_b) == 39078
contract = contract_b.decode()
for table, literal in zip(get('literal-contract-source.json')['tables'], originals):
    assert table['name'] == literal[2]
    assert table['literal_body_sha256'] == meta(literal[3].encode())['sha256']
    statement = f'theorem {literal[2]}_literal :\n    _root_.WitegNumericInstructions.{literal[2]} = ([{literal[3]}] : List Nat) := by\n  decide +kernel'
    assert statement in contract
assert '_root_.WitegRejectedCover.RowsClosed →\n      _root_.' + TYPE + ' :=' in contract
assert '@_root_.WitegRejectedCover.registered_of_rows' in contract
assert '((∀ w ∈ _root_.WitegRejectedCover.ordinaryRows,\n      (_root_.WitegForest.searchMode w 53 .ordinary).unresolved = 0) ∧\n     (∀ w ∈ _root_.WitegRejectedCover.sixHoleRows,\n      (_root_.WitegForest.searchMode w 53 .sixHoles).unresolved = 0)) := rfl' in contract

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
assert transport['file_count'] == len(transport['files']) == 58
assert transport['validated_command_streams'] == 36
for path, record in transport['files'].items():
    bound(files[path], record, 'transport file index ' + path)
indexed_texts = {p: files[p].decode() for p in transport['files']}
indexed_bytes = json.dumps(indexed_texts, ensure_ascii=True, sort_keys=True, separators=(',', ':')).encode()
assert len(indexed_bytes) == transport['indexed_payload_bytes']
assert meta(indexed_bytes)['sha256'] == transport['indexed_payload_sha256']
assert get('evidence-chunk-index.json') == AUTH['chunk_index']
texts = {}
for path, data in files.items():
    try:
        value = data.decode('utf-8')
    except UnicodeDecodeError:
        continue
    if '\0' not in value:
        assert value.encode() == data
        texts[path] = value
text_index = {p: meta(v.encode()) for p, v in texts.items()}
nontransport = {p: v for p, v in texts.items() if p not in AUTH['textIndex']}
report = {
    'schema': 'e1052-integrated-packing-independent-actual-review-v1', 'session_id': SESSION,
    'reviewer': '/root/audit_prs', 'status': 'ACTUAL_INTEGRATED_PACKING_PREFIX_AND_ORIGINAL_LITERAL_CONTRACTS_AUTHENTICATED',
    'run_id': AUTH['run_id'], 'job_id': AUTH['job_id'], 'head': HEAD,
    'artifact': {'id': AUTH['artifact']['id'], **meta(archive_bytes)},
    'archive_members_rehashed': len(files), 'all_text_files': len(texts), 'nontransport_text_files': len(nontransport),
    'nested_native_imports_rehashed': 24, 'compiled_objects_rehashed': 2,
    'fresh_log_chunks': 7, 'envelope_bytes': 1290942, 'indexed_text_files': 58, 'transport_metadata_files': 1,
    'commands': 12, 'raw_streams': 36, 'strict_compiles': 2, 'independent_kernel_replays': 2,
    'exact_source_position_allowed_axiom_reports': 32, 'empty_axiom_literal_and_count_reports': 25,
    'proof_commands': proof_commands, 'source_budget': status['source_budget'],
    'original_rows': status['original_rows'], 'original_values_independently_decoded': decoded_count,
    'original_literal_tables': 24, 'inverse_pruned': meta(inverse_pruned), 'inverse_base': meta(inverse_base),
    'inverse_original': meta(inverse_original), 'unchanged_surviving_original_non_table_bytes': True,
    'independent_original_literal_builder_reproduced': True, 'original_conditional_H3_and_RowsClosed_contracts_exact': True,
    'maximum_command_RSS_kib': maximum_rss_kib,
    'source_review': '71ce150f693b4619139d8218126ffe5bd44de8d4',
    'gate_review': 'ade422fa3b09fb4d6bc8017110d5626e6aa01ee9',
    'compiler_archive_redownloaded_by_this_reviewer': False, 'new_Lean_jobs': 0, 'ref_writes': 0,
    'concrete_row_closures_supplied': 0, 'full_H3_proof': False, 'stock_verdict': None,
}
for name, value in [('archive-inventory.json', inventory),
                    ('native-inventory.json', [{'path': p, **meta(b)} for p, b in native.items()]),
                    ('full-text-index.json', text_index), ('review.json', report)]:
    (HERE / name).write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')
# This complete text bundle is separate from the verdict so a full disk cannot
# discard the verified report. It preserves every UTF-8 byte, including CR.
bundle = (json.dumps(texts, ensure_ascii=True, sort_keys=True, separators=(',', ':')) + '\n').encode()
if shutil.disk_usage(HERE).free > len(bundle) + 2 ** 20:
    (HERE / 'full-text-receipts.json').write_bytes(bundle)
    report['full_text_bundle_materialized'] = True
    report['full_text_bundle'] = meta(bundle)
else:
    report['full_text_bundle_materialized'] = False
    report['full_text_bundle'] = meta(bundle)
    report['full_text_bundle_note'] = 'Exact text remains reconstructible from API-hash-bound artifact; insufficient free disk for a duplicate bundle.'
(HERE / 'review.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps(report, indent=2, sort_keys=True))
