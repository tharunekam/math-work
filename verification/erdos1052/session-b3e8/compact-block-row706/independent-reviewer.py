#!/usr/bin/env python3
"""Authenticate actual compact row706 proof receipts without rerunning Lean."""
import hashlib
import json
import re
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
ROOT = WORK / 'block-proof-b3e8'
PROJECT = ROOT / 'project-02'
WORKSPACE = WORK.parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def meta(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

def bound(b, r, label):
    m = meta(b)
    for key in ['bytes', 'sha256', 'git_blob']:
        if key in r:
            assert m[key] == r[key], (label, key)

accepted = ['attempt-02', 'attempt-04-finish']
attempts = ['attempt-01', 'attempt-02', 'attempt-03-finish', 'attempt-04-finish']
command_counts, all_reports, commands_seen = {}, [], []
all_streams = 0
maximum_rss = 0
accepted_compile_count = 0
accepted_replay_count = 0
expected_names = {
    'BlockChecksB3e8': ['all_original_checks'],
    'BlockFinishB3e8': ['claims_preserve_residual', 'residual_closed', 'position', 'accepted', 'closed'],
    'BlockGuardB3e8': ['position_exact', 'accepted_exact', 'closed_exact'],
}
for attempt in attempts:
    directory = ROOT / attempt
    commands = json.loads((directory / 'commands.json').read_bytes())
    command_counts[attempt] = len(commands)
    assert [c['index'] for c in commands] == list(range(len(commands)))
    assert len({c['label'] for c in commands}) == len(commands)
    for command in commands:
        for field in ['stdout', 'stderr', 'resources']:
            rec = command[field]
            path = directory / rec['path']
            assert path.resolve().is_relative_to(directory.resolve())
            bound(path.read_bytes(), rec, attempt + '/' + rec['path'])
            all_streams += 1
        if attempt not in accepted:
            continue
        assert command['status'] == 'passed' and command['exit_code'] == 0 and command['failure_reason'] is None
        assert command['rss_limit_mib'] == 3500 and command['elapsed_seconds'] < command['timeout_seconds']
        assert command['cwd'] == str(PROJECT)
        assert command['environment']['LEAN_PATH'] == str(PROJECT) + ':' + str(WORKSPACE / 'h3-inputs')
        samples = [json.loads(line) for line in (directory / command['resources']['path']).read_bytes().splitlines()]
        assert samples and max(r['rss_bytes'] for r in samples) == command['peak_sampled_group_rss_bytes']
        assert all(0 <= r['rss_bytes'] <= 3500 * 1024 ** 2 for r in samples)
        assert all(samples[i]['elapsed_seconds'] <= samples[i+1]['elapsed_seconds'] for i in range(len(samples)-1))
        maximum_rss = max(maximum_rss, command['peak_sampled_group_rss_bytes'])
        stdout = (directory / command['stdout']['path']).read_bytes()
        stderr = (directory / command['stderr']['path']).read_bytes()
        assert stderr == b''
        if command['label'] == 'lean-version':
            assert command['argv'] == ['lean', '--version']
            assert b'4.33.1' in stdout and b'819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in stdout
            continue
        kind, module = command['label'].split('-', 1)
        if kind == 'compile':
            path = module.replace('.', '/')
            assert command['argv'] == ['lean', '--trust=0', '-M3500', '-j1', '-DElab.async=false', '-DwarningAsError=true',
                                       '--json', '-o', path + '.olean', path + '.lean']
            assert command['timeout_seconds'] == 300
            source = (PROJECT / (path + '.lean')).read_bytes().decode()
            found = []
            for line in stdout.decode().splitlines():
                event = json.loads(line)
                assert event['severity'] == 'information'
                m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", event['data'], re.S)
                assert m
                name = m.group(1)
                axioms = [a.strip() for a in (m.group(2) or '').split(',') if a.strip()]
                assert set(axioms) <= ALLOWED
                printed = source.splitlines()[event['pos']['line'] - 1].strip()
                assert printed == '#print axioms ' + name.rsplit('.', 1)[-1]
                found.append(name.rsplit('.', 1)[-1])
                all_reports.append({'declaration': name, 'axioms': axioms})
            assert found == expected_names.get(module, []), module
            assert (PROJECT / (path + '.olean')).is_file()
            accepted_compile_count += 1
        elif kind == 'kernel':
            assert command['argv'] == ['leanchecker', '-v', module]
            assert command['timeout_seconds'] == 300
            assert 'replaying ' + module in stdout.decode().splitlines()
            accepted_replay_count += 1
        else:
            raise AssertionError(command['label'])
        commands_seen.append({'attempt': attempt, 'label': command['label'], 'elapsed_seconds': command['elapsed_seconds'],
                              'peak_sampled_group_rss_bytes': command['peak_sampled_group_rss_bytes']})
    if attempt not in accepted:
        assert (directory / 'failure.json').is_file()
        assert any(c['status'] != 'passed' and c['exit_code'] != 0 for c in commands)
assert command_counts == {'attempt-01': 8, 'attempt-02': 9, 'attempt-03-finish': 2, 'attempt-04-finish': 5}
assert all_streams == 72 and accepted_compile_count == accepted_replay_count == 6
results = [json.loads((ROOT / attempt / 'result.json').read_bytes()) for attempt in accepted]
assert all_reports == results[0]['axiom_reports'] + results[1]['axiom_reports']
assert len(all_reports) == 9

# Bind the prior accepted hosted row through its actual artifact digest, then
# compare every segment parameter, all cursor bytes, and final literal types.
old_zip = WORK / 'rows706-708-b3e8/actual/row706.zip'
old_zip_bytes = old_zip.read_bytes()
assert len(old_zip_bytes) == 8945118
assert hashlib.sha256(old_zip_bytes).hexdigest() == 'dba312c6a56a97f0b29dfefeb3f871e623164933a988c1fe4397e5af6939be14'
prefix = 'proof-source/lemmas/E1052SessionB3e8/Row706/'
with zipfile.ZipFile(old_zip) as archive:
    original = {name: archive.read(prefix + name) for name in [f'Segment{i:02d}.lean' for i in range(27)] + ['Final.lean', 'Cursors.lean']}
    core_object = archive.read('verification/project/PureNumericDefault.olean')
assert core_object == (WORKSPACE / 'h3-inputs/PureNumericDefault.olean').read_bytes()
assert meta(core_object)['sha256'] == '17d6165e17493bfb30a5eff642ed152c886213d6f3b9c8b9f805c6779833f9b9'
assert original['Cursors.lean'] == (PROJECT / 'lemmas/E1052SessionB3e8/Row706/Cursors.lean').read_bytes()
assert meta(original['Cursors.lean'])['sha256'] == '9fdaf2a8f8d80a9d89c13ea5dcdb2d9d822128bcf2f1c0fa811143e940a01df4'
block = (PROJECT / 'BlockChecksB3e8.lean').read_bytes()
finish = (PROJECT / 'BlockFinishB3e8.lean').read_bytes()
guard = (PROJECT / 'BlockGuardB3e8.lean').read_bytes()
block_text, finish_text, guard_text = (b.decode() for b in [block, finish, guard])
cursor_names = [s.strip() for s in re.search(r'def cursors : List Cursor := \[([^\]]+)\]', block_text).group(1).split(',')]
fuels = [int(s.strip()) for s in re.search(r'def fuels : List Nat := \[([^\]]+)\]', block_text).group(1).split(',')]
assert cursor_names == [f'cursor{i:02d}' for i in range(28)]
assert fuels == [32] * 27
for i in range(27):
    text = original[f'Segment{i:02d}.lean'].decode()
    expected = f'checkSegment WitegSingleExceptions.filter 15569 53 .ordinary\n      70368744177664 {fuels[i]} {cursor_names[i]} {cursor_names[i+1]} = true'
    assert expected in text
assert 'checkSegment WitegSingleExceptions.filter 15569 53 .ordinary\n    70368744177664 (fuels.getD i 0)\n    (cursors.getD i ([], 0)) (cursors.getD (i+1) ([], 0))' in block_text
assert '| 0 => True\n  | count+1 => test first = true ∧ Claims (first+1) count' in block_text
assert 'theorem all_original_checks : Claims 0 27 := by\n  repeat\' apply And.intro\n  all_goals first | exact True.intro | decide +kernel' in block_text
assert 'induction count generalizing first with' in finish_text
assert 'checkSegment_preserves_residual WitegSingleExceptions.filter\n      15569 53 .ordinary 70368744177664 (fuels.getD first 0)' in finish_text
assert 'simpa only [rowResidual, Nat.add_assoc, Nat.add_comm 1 count] using ih (first + 1) h.2' in finish_text
assert 'claims_preserve_residual 0 27 all_original_checks' in finish_text
assert 'theorem residual_closed : rowResidual cursor00 = some 0 :=' in finish_text
types = {}
for name in ['position', 'accepted', 'closed']:
    typ = re.search(r'(?ms)^theorem ' + name + r'\s*:\s*(.*?)\s*:=', original['Final.lean'].decode()).group(1)
    types[name] = typ
    assert f'theorem {name}_exact : {typ} :=\n  E1052H3B3e8.BlockExperiment.{name}' in guard_text
    new_typ = re.search(r'(?ms)^theorem ' + name + r'\s*:\s*(.*?)\s*:=', finish_text).group(1)
    assert new_typ.replace('WitegNumericInstructions.test', 'test') == typ
assert 'ordinaryRows[474]? = some 15569' in types['position']
assert '(searchMode 15569 53 .ordinary).unresolved = 0' == types['closed']
literal = re.search(r'test \.ordinary 15569 (0x[0-9a-f]+) = true', types['accepted']).group(1)
assert int(literal, 16) % 128 == 46 and 2 ** 46 == 70368744177664

binding = json.loads((ROOT / 'attempt-02/source-binding.json').read_bytes())
assert binding['fuels'] == fuels and binding['new_source_bytes'] == len(block) == 1401
assert binding['new_source_sha256'] == meta(block)['sha256']
for rec in binding['sources']:
    bound((PROJECT / rec['path']).read_bytes(), rec, 'accepted source')
finish_binding = json.loads((ROOT / 'attempt-04-finish/source-and-native-binding.json').read_bytes())
assert finish_binding['original_final_sha256'] == meta(original['Final.lean'])['sha256']
for rec in finish_binding['bindings']:
    bound(Path(rec['path']).read_bytes(), rec, 'actual source/native/compiler binding')
milestone = json.loads((ROOT / 'milestone.json').read_bytes())
for rec in milestone['native_object_bindings']:
    bound((ROOT / rec['path']).read_bytes(), rec, 'retained native object')
assert meta((WORKSPACE / 'h3-inputs/PureNumericDefault.lean').read_bytes())['git_blob'] == '900aa63f3c5c4f730f6bd0cf57e7bcab624fd965'
assert meta((WORKSPACE / 'toolchain/lean-4.33.1-linux/bin/lean').read_bytes())['sha256'] == 'e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550'
assert meta((WORKSPACE / 'toolchain/lean-4.33.1-linux/bin/leanchecker').read_bytes())['sha256'] == '84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0'
recorder = (WORKSPACE / 'math-work/verification/erdos1052/session-b3e8/row688/verify.py').read_bytes()
assert meta(recorder)['git_blob'] == 'c9f4217694fffe739d449530ba513a704cc8c6be'

strip_imports = lambda b: b''.join(line for line in b.splitlines(keepends=True) if not line.startswith(b'import '))
old_proofs = [original[f'Segment{i:02d}.lean'] for i in range(27)] + [original['Final.lean']]
budget = json.loads((ROOT / 'budget.json').read_bytes())
assert sum(map(len, old_proofs)) == budget['original_27_segments_and_final_bytes'] == 28369
assert len(block) + len(finish) == budget['compact_checks_and_final_bytes'] == 4200
assert sum(len(strip_imports(b)) for b in old_proofs) == budget['original_without_imports_bytes'] == 25831
assert len(strip_imports(block)) + len(strip_imports(finish)) == budget['compact_without_imports_bytes'] == 4131
assert len(original['Cursors.lean']) == budget['unchanged_cursors_bytes'] == 58001
assert budget['flattened_source_saving'] == 25831 - 4131 == 21700
assert budget['module_source_saving'] == 28369 - 4200 == 24169

# The immutable packet's every supplied UTF-8 text is content-addressed, including
# rejected attempts; no failed receipt is promoted into the accepted verdict.
packet = json.loads((ROOT / 'packet-index.json').read_bytes())
payload = json.loads((ROOT / 'upload-payload.json').read_bytes())
assert len(packet['tree_entries']) == 133 and len(payload) == len(packet['files']) == 132
by_path = {f['path']: f for f in packet['files']}
assert len(by_path) == 132
for item in payload:
    b = item['content'].encode('utf-8')
    bound(b, item, 'packet text ' + item['path'])
    assert {k: v for k, v in item.items() if k != 'content'} == by_path[item['path']]

report = {
    'schema': 'e1052-compact-row706-independent-actual-review-v1',
    'session_id': 'sess-20261214-0606-b3e8', 'reviewer': '/root/audit_prs',
    'status': 'EXACT27_ORIGINAL_CHECKS_AND_COMPACT_ROW_CLOSURE_RECEIPTS_AUTHENTICATED',
    'accepted_attempts': accepted, 'retained_failed_attempts': ['attempt-01', 'attempt-03-finish'],
    'command_counts': command_counts, 'total_recorded_commands': sum(command_counts.values()),
    'all_retained_raw_streams_authenticated': all_streams, 'accepted_strict_compiles': 6,
    'accepted_independent_kernel_replays': 6, 'exact_source_position_allowed_axiom_reports': 9,
    'original_hosted_row_run': 49243525594,
    'original_hosted_row_artifact': {'id': 16730109274, **meta(old_zip_bytes)},
    'original_mode_base_index': {'mode': 'ordinary', 'base': 15569, 'index': 474},
    'original_segment_fuels_and_all28_cursors_unchanged': True,
    'original_literal_position_acceptance_and_closed_types_checked': True,
    'sources': {n: meta((PROJECT / n).read_bytes()) for n in ['BlockChecksB3e8.lean', 'BlockFinishB3e8.lean', 'BlockGuardB3e8.lean']},
    'budget': budget, 'packet_text_files_bound': 132, 'packet_entries': 133,
    'packet_index': meta((ROOT / 'packet-index.json').read_bytes()),
    'maximum_accepted_sampled_group_RSS_bytes': maximum_rss,
    'accepted_commands': commands_seen,
    'recorder': meta(recorder),
    'source_accounting_scope': 'Proof modules only: all unchanged cursor data and common residual/core sources remain required; literal verification guard excluded from submission size. No whole-H3 fit is inferred.',
    'local_receipt_scope': 'Authenticated actual retained local command/source/native receipts; prior core object independently matched the accepted hosted artifact. No new proof execution.',
    'new_Lean_jobs': 0, 'ref_writes': 0, 'new_row_closures_supplied': 0,
    'full_H3_proof': False, 'stock_verdict': None,
}
(HERE / 'review.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps({k: report[k] for k in ['status', 'command_counts', 'all_retained_raw_streams_authenticated', 'accepted_strict_compiles', 'accepted_independent_kernel_replays', 'budget', 'packet_index']}, indent=2))
