#!/usr/bin/env python3
"""Independent read-only authentication of actual numeric packing proof evidence.

The ZIP is downloaded into memory. No Lean process or ref mutation is performed.
Refresh only download.private.json with the GitHub artifact reader if necessary.
"""
import ast
import hashlib
import io
import json
import re
import stat
import urllib.request
import zipfile
from pathlib import Path, PurePosixPath

HERE = Path(__file__).resolve().parent
PEER = HERE.parent / 'runtime_review/packing_gate'
AUTH = json.loads((HERE / 'log-auth.json').read_bytes())
URL = json.loads((HERE / 'download.private.json').read_bytes())['url']
SOURCE_PINS = {
    'PureNumericDefault': '900aa63f3c5c4f730f6bd0cf57e7bcab624fd965',
    'NumericPackingB3e8': '3ba56d287e9309a21af20f82983e90f38a411521',
    'NumericPackingContractsB3e8': '1478d917d14cf190e9cf9d884f07859f71190eee',
    'NumericPackingTablesB3e8': '477e82cfb65b6817a0ac30244247fc51731200f9',
    'NumericPackingTableContractsB3e8': 'cb8880b4567c4183b933ab590950c2c5437d95be',
    'NumericPackingTypeGuardB3e8': '5ca1543cab8ff44f37a4043efd2c0d628f851d9a',
}
ORDER = list(SOURCE_PINS)

def meta(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

def bound(b, rec, label):
    actual = meta(b)
    for key in ['bytes', 'sha256', 'git_blob']:
        if key in rec:
            assert actual[key] == rec[key], (label, key)

assert AUTH['run_id'] == 49250686633 and AUTH['job_id'] == 151519685335
assert AUTH['head'] == '50ba659a9ca6530793c36d2f5a193553a975d32c'
assert AUTH['event'] == 'push' and AUTH['attempt'] == 1 and AUTH['conclusion'] == 'success'
assert AUTH['artifact']['id'] == 16732249316
with urllib.request.urlopen(URL, timeout=60) as response:
    archive_bytes = response.read()
bound(archive_bytes, {'bytes': AUTH['artifact']['size_in_bytes'],
                     'sha256': AUTH['artifact']['digest'].removeprefix('sha256:')}, 'actual API artifact')
assert len(archive_bytes) == 4745103
files, inventory = {}, []
with zipfile.ZipFile(io.BytesIO(archive_bytes)) as archive:
    names = [m.filename for m in archive.infolist()]
    assert len(names) == len(set(names)) == 68
    for member in archive.infolist():
        path = PurePosixPath(member.filename)
        assert not path.is_absolute() and '..' not in path.parts and '\\' not in member.filename
        assert not stat.S_ISLNK(member.external_attr >> 16) and not member.is_dir()
        b = archive.read(member)  # verifies each CRC as well
        assert len(b) == member.file_size
        files[member.filename] = b
        inventory.append({'path': member.filename, 'crc32': member.CRC, **meta(b)})
for path, rec in AUTH['textIndex'].items():
    bound(files[path], rec, 'independent actual log text ' + path)
get = lambda p: json.loads(files[p])
manifest, binding, status, objects = (get(p) for p in ['manifest.json', 'source-binding.json', 'status.json', 'module-objects.json'])
assert meta(files['check.py'])['git_blob'] == 'c2bfbc9f419f7967acb10cedc186b750418d56a5'
assert meta(files['manifest.json'])['git_blob'] == '8fce0571d3ba108ae529889f3adbf5fe19b960d1'
assert meta(files['workflow.yml'])['git_blob'] == '89f99d3173fa7b3001f878f37099f41dd2268762'
assert binding['harness_commit'] == AUTH['head'] and int(binding['github_run_id']) == AUTH['run_id']
assert binding['github_run_attempt'] == '1'
assert binding['github_workflow_ref'] == 'tharunekam/math-work/' + AUTH['workflow'] + '@refs/heads/swarm/problem-Erdos1052.erdos_1052'
for key, path in [('driver', 'check.py'), ('manifest', 'manifest.json'), ('workflow', 'workflow.yml')]:
    bound(files[path], binding[key], key)
assert status['status'] == 'EXACT_NUMERIC_PACKING_VALUES_VERIFIED'
assert status['source_binding_sha256'] == meta(files['source-binding.json'])['sha256']
assert status['commands_sha256_at_acceptance'] == meta(files['commands.json'])['sha256']
assert status['compile_trust_level'] == 0
for key in ['all_numeric_axiom_reports_empty', 'fresh_objects', 'identities_verified_by_Lean',
            'strict_warning_check', 'synchronous_elaboration']:
    assert status[key] is True
assert status['identity_counts'] == {'scalar': 922, 'table': 24}
assert status['exact_type_guards'] == {'scalar': 922, 'table': 24, 'original_checker_rewrite': 24}
assert status['concrete_row_closures_supplied'] == 0 and status['full_H3_proof'] is False and status['stock_verdict'] is None
assert manifest['compile_order'] + ['NumericPackingTypeGuardB3e8'] == status['independent_kernel_replay_modules'] == ORDER
assert get('compiler-archive.json')['bytes'] == 570405234
assert get('compiler-archive.json')['sha256'] == manifest['lean_archive_sha256'] == '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235'
assert get('executables.json')['lean']['sha256'] == 'e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550'
assert get('executables.json')['leanchecker']['sha256'] == '84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0'
assert b'4.33.1' in files['lean-version.stdout']

commands = get('commands.json')
assert len(commands) == AUTH['commands'] == 15
assert len({c['name'] for c in commands}) == 15
by_name = {c['name']: c for c in commands}
max_child_rss_kib = 0
for command in commands:
    assert command['exit_code'] == 0 and command['spawn_error'] is None
    assert command['terminated_by_harness'] is False and command['timeout_seconds'] == 600
    assert 0 < command['elapsed_seconds'] < 600
    for stream in ['stdout', 'stderr', 'resources']:
        r = command[stream]
        bound(files[PurePosixPath(r['path']).name], r, command['name'] + ':' + stream)
    resource = get(PurePosixPath(command['resources']['path']).name)
    assert resource['actual_exit_code'] == 0 and resource['terminated_by_harness'] is False
    assert 'not a per-command peak' in resource['maxrss_note']
    max_child_rss_kib = max(max_child_rss_kib, resource['child_maxrss_cumulative_kib'])

names = [f'ordinary{i}' for i in range(22)] + ['sixHoles0', 'sixHoles1']
expected_reports = {
    'NumericPackingContractsB3e8': [f'E1052H3B3e8.NumericPacking.Contracts.original_{i:03d}' for i in range(922)],
    'NumericPackingTableContractsB3e8': [f'E1052H3B3e8.NumericPacking.TableContracts.{n}_exact' for n in names],
    'NumericPackingTypeGuardB3e8': [f'E1052H3B3e8.NumericPacking.TableContracts.{n}_exact' for n in names],
}
actual_reports = []
for module in ORDER:
    source = files['modules/' + module + '.lean']
    assert meta(source)['git_blob'] == SOURCE_PINS[module]
    record = objects[module]
    bound(source, record['source'], 'actual compiled source ' + module)
    assert record['strict_compile_passed'] and record['kernel_replay_passed']
    assert len(record['objects']) == 1
    bound(files['modules/' + module + '.olean'], record['objects'][0], 'actual native object ' + module)
    assert record['objects'][0] in status['objects']
    if module != 'NumericPackingTypeGuardB3e8':
        bound(source, manifest['sources'][module + '.lean'], 'manifest source ' + module)
        assert source == (PEER / 'sources' / (module + '.lean')).read_bytes()
    else:
        bound(source, binding['generated_exact_type_guard'], 'generated guard')
        assert source == (PEER / (module + '.lean')).read_bytes()
    compile_cmd = by_name['compile-' + module]
    assert compile_cmd['argv'] == ['lean', '--trust=0', '-j1', '-DElab.async=false', '-DwarningAsError=true',
                                  '-M3500', '--json', '-o', record['objects'][0]['path'], record['source']['path']]
    assert compile_cmd['LEAN_NUM_THREADS'] == '1'
    assert compile_cmd['LEAN_PATH'] == compile_cmd['cwd'] == '/home/runner/work/math-work/math-work/result/modules'
    kernel_cmd = by_name['kernel-' + module]
    assert kernel_cmd['argv'] == ['leanchecker', '-v', module]
    assert kernel_cmd['LEAN_NUM_THREADS'] == '1' and kernel_cmd['LEAN_PATH'] == compile_cmd['LEAN_PATH']
    assert files['compile-' + module + '.stderr'] == files['kernel-' + module + '.stderr'] == b''
    assert 'replaying ' + module in files['kernel-' + module + '.stdout'].decode().splitlines()
    found = []
    for line in files['compile-' + module + '.stdout'].decode().splitlines():
        event = json.loads(line)
        assert event['severity'] == 'information' and event['fileName'] == record['source']['path']
        m = re.fullmatch(r"'([^']+)' does not depend on any axioms", event['data'])
        assert m
        name = m.group(1)
        line_no = event['pos']['line']
        printed_name = name.rsplit('.', 1)[-1] if module == 'NumericPackingContractsB3e8' else name
        assert source.decode().splitlines()[line_no - 1].strip() == '#print axioms ' + printed_name
        report = {'axioms': [], 'module': module, 'name': name, 'report': event['data'], 'source_line': line_no}
        actual_reports.append(report)
        found.append(name)
    assert found == expected_reports.get(module, []), module
assert actual_reports == status['axiom_audits'] and len(actual_reports) == 970
assert len(status['objects']) == 6

# Reconstruct all exact table/scalar/unchanged-checker guards using the previously
# reviewed pure constructors, then separately decode the entire original corpus.
tree = ast.parse(files['check.py'])
constant_names = {'NAMESPACE', 'ORDER', 'TABLE_NAMES', 'TABLE_LENGTHS', 'CORE_SHA', 'CORE_BLOB', 'CONS_CONGR', 'PACKING_HELPER_TEMPLATE'}
function_names = {'need', 'digest', 'sha', 'git_blob', 'record', 'table_source', 'literal', 'inspect_sources', 'make_tables', 'make_table_contracts', 'make_type_guard'}
selected = [n for n in tree.body if
            (isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id in constant_names for t in n.targets)) or
            (isinstance(n, ast.FunctionDef) and n.name in function_names)]
env = {'hashlib': hashlib, 'json': json, 're': re, 'Path': Path, 'MANIFEST': manifest}
exec(compile(ast.Module(body=selected, type_ignores=[]), '<pre-reviewed pure inspectors>', 'exec'), env)
inspected, encoded, originals = env['inspect_sources'](PEER / 'sources')
assert env['make_type_guard'](encoded, originals).encode() == files['modules/NumericPackingTypeGuardB3e8.lean']
helper = files['modules/NumericPackingB3e8.lean'].decode()
dictionary_literals = re.findall(r'let z := \((0x[0-9a-f]+) >>>', helper)
assert len(dictionary_literals) == 1
dictionary = int(dictionary_literals[0], 16)
entries = []
for i in range(512):
    item = (dictionary // 2 ** (36 * i)) % 2 ** 36
    digits, value = item % 16, item // 16
    assert 1 <= digits <= 8 and value < 16 ** digits
    entries.append((value, digits))
pattern = r'^def (ordinary\d+|sixHoles\d+) : List Nat := \[([^\]]*)\]'
old_tables = re.findall(pattern, files['modules/PureNumericDefault.lean'].decode(), re.M)
new_tables = re.findall(pattern, files['modules/NumericPackingTablesB3e8.lean'].decode(), re.M)
assert [n for n, _ in old_tables] == [n for n, _ in new_tables] == names
offset = 0
for (name, old_body), (_, new_body) in zip(old_tables, new_tables):
    old_values = [int(v.strip(), 16) for v in old_body.split(',')]
    expressions = new_body.split(',')
    assert len(old_values) == len(expressions)
    for old, expression in zip(old_values, expressions):
        m = re.fullmatch(r'\s*d\s+(0x[0-9a-f]+)\s*', expression)
        assert m
        word = int(m[1], 16)
        pieces = []
        while word > 1:
            token, word = word % 512, word // 512
            value, digits = entries[token]
            pieces.append(format(value, '0' + str(digits) + 'x'))
        assert word == 1 and int(''.join(reversed(pieces)), 16) == old == originals[offset]
        offset += 1
assert offset == 922 and inspected['all_original_Nat_values_equal'] is True
transport = get('evidence-transport.json')
assert transport['file_count'] == len(transport['files']) == 55
assert transport['validated_command_streams'] == 45
assert get('evidence-chunk-index.json') == AUTH['chunk_index']
for path, rec in transport['files'].items():
    bound(files[path], rec, 'artifact transport inventory ' + path)

report = {
    'schema': 'e1052-bpe-numeric-independent-actual-review-v1', 'session_id': 'sess-20261214-0606-b3e8',
    'reviewer': '/root/audit_prs', 'status': 'ACTUAL_EXACT_NUMERIC_IDENTITIES_AND_ALL_EVIDENCE_AUTHENTICATED',
    'run_id': AUTH['run_id'], 'job_id': AUTH['job_id'], 'head': AUTH['head'],
    'artifact': {'id': AUTH['artifact']['id'], **meta(archive_bytes)},
    'members_crc_and_hash_checked': len(files), 'native_objects_checked': 6,
    'fresh_log_chunks': 6, 'envelope_bytes': AUTH['chunk_index']['envelope_bytes'],
    'indexed_text_files': 55, 'transport_metadata_files': 1, 'raw_command_streams': 45,
    'all_commands': 15, 'strict_trust0_one_thread_M3500_compiles': 6, 'independent_kernel_replays': 6,
    'original_scalar_identities': 922, 'original_table_identities': 24,
    'unchanged_original_checker_rewrites': 24, 'exact_position_empty_axiom_reports': 970,
    'distinct_named_identity_theorems': 946, 'table_audits_repeated_in_exact_type_guard': 24,
    'independent_Python_exact_original_decodings': 922, 'deterministic_guard_reconstruction_matches': True,
    'maximum_reported_driver_cumulative_child_RSS_kib': max_child_rss_kib,
    'RSS_scope': 'RUSAGE_CHILDREN cumulative maximum as explicitly labeled by the pinned driver; not a per-command peak.',
    'source_review': 'd3f6c6e823cd94322c1003666039d1c0b8b1c6c1',
    'source_reviewer': '422c37250ef31b0a3476b379edcfc11133771c70',
    'new_Lean_jobs': 0, 'ref_writes': 0, 'concrete_row_closures_supplied': 0,
    'full_H3_proof': False, 'stock_verdict': None,
    'compiler_archive_redownloaded_by_this_reviewer': False,
    'source_option_note': 'Unchanged helper/scalar maxHeartbeats0 remains under the actual 600-second external deadline; this finite gate gives no upstream-stock eligibility verdict.',
}
(HERE / 'archive-inventory.json').write_text(json.dumps(inventory, indent=2, sort_keys=True) + '\n')
(HERE / 'review.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps(report, indent=2, sort_keys=True))
