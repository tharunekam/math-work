#!/usr/bin/env python3
"""Authenticate a completed Row841 compact proof without rerunning Lean."""
import ast
import contextlib
import hashlib
import io
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
WS = WORK.parent
FRONTIER = WORK / 'frontier-block-b3e8'
PROJECT = FRONTIER / 'project'
SESSION = 'sess-20261214-0606-b3e8'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
NS = 'E1052SessionB3e8.Row841Compact'
PREFIX = 'lemmas.E1052SessionB3e8.Row841Compact'

# Reuse only the five already published pure read/authentication functions.
# No top-level code from the partial checkpoint reviewer is executed, and its
# timestamped result is never regenerated or changed.
previous = (HERE / 'authenticate_checkpoint.py').read_bytes()
previous_hash = hashlib.sha1(b'blob ' + str(len(previous)).encode() + b'\0' + previous).hexdigest()
assert previous_hash == 'bdb9fd560b492b876d71318218ec1fb8dab1579c'
names = ['meta', 'bound', 'js', 'load', 'authenticate_commands']
definitions = [n for n in ast.parse(previous).body if isinstance(n, ast.FunctionDef) and n.name in names]
assert [n.name for n in definitions] == names
exec(compile(ast.Module(body=definitions, type_ignores=[]), '<published authentication functions only>', 'exec'), globals())

manifest_b = (FRONTIER / 'source-manifest.json').read_bytes()
assert meta(manifest_b)['git_blob'] == '9c141efaeeeda9f476af662b7d3c2497948435a8'
manifest = json.loads(manifest_b)
original_manifest_b = (FRONTIER / 'finish-01/source-manifest.json').read_bytes()
original_manifest = json.loads(original_manifest_b)
assert original_manifest == load(FRONTIER / 'init-01/source-manifest.json')
source_review_b = (HERE / 'review.json').read_bytes()
assert meta(source_review_b)['git_blob'] == 'cc66ccb24cd7680f07c7ad465236cc76d2476b3b'
source_review = json.loads(source_review_b)
bound((FRONTIER / 'finish-01/pre-repair-source-manifest.json').read_bytes(), source_review['manifest'])
assert meta((FRONTIER / 'run.py').read_bytes())['git_blob'] == '9e53c02796a25e67d765d7a87c67ce8b3bbf8dbf'
generator_b = (FRONTIER / 'generate.py').read_bytes()
assert meta(generator_b)['git_blob'] == '466764ad6b81dac554af46c2f9cb4f741573daac'
verifier_b = (WS / 'math-work/verification/erdos1052/session-b3e8/row688/verify.py').read_bytes()
assert meta(verifier_b)['git_blob'] == 'c9f4217694fffe739d449530ba513a704cc8c6be'
core_b = (WS / 'h3-inputs/PureNumericDefault.lean').read_bytes()
assert meta(core_b)['git_blob'] == '900aa63f3c5c4f730f6bd0cf57e7bcab624fd965'
sources = {r['path']: (PROJECT / r['path']).read_bytes() for r in manifest['sources']}
assert len(sources) == 23
for r in manifest['sources']: bound(sources[r['path']], r)
final_path = 'lemmas/E1052SessionB3e8/Row841Compact/Final.lean'
original_final = (FRONTIER / 'finish-01/source-snapshot' / final_path).read_bytes()
intermediate_final = (FRONTIER / 'finish-02/source-snapshot' / final_path).read_bytes()
needle = b'(codeAt 0) (codeAt 3837) rfl rfl initial_code terminal_code complete_frontier'
replacement = b'(codeAt 0) (codeAt 3837) (by decide +kernel) (by decide +kernel) initial_code terminal_code complete_frontier'
assert original_final.count(needle) == 1
assert sources[final_path] == original_final.replace(needle, replacement)
assert intermediate_final == original_final.replace(needle, b'(codeAt 0) (codeAt 3837) rfl (by decide +kernel) initial_code terminal_code complete_frontier')
assert len(sources[final_path]) == 5914 and len(sources[final_path]) - len(original_final) == 32
assert meta(sources[final_path])['git_blob'] == '998c8d418872dddb7c82fc2dd02fcd0126a90990'
for r in original_manifest['sources']:
    if r['path'] != final_path: bound(sources[r['path']], r)
restored_manifest = json.loads(manifest_b)
repair = restored_manifest.pop('endpoint_repair')
assert repair['proof_only_delta_bytes'] == 32 and repair['second_failed_attempt'] == 'finish-02'
assert restored_manifest['source_status'] == 'SOURCE_ONLY_WITH_MINIMAL_ENDPOINT_REPAIR'
restored_manifest['source_status'] = 'SOURCE_ONLY'
for key in ['candidate_bytes_excluding_shared_frontier_residual_helpers', 'candidate_flattened_bytes_excluding_shared_helpers', 'candidate_flattened_bytes_including_unchanged_shared_helpers']:
    restored_manifest[key] -= 32
restored_manifest['sources'] = original_manifest['sources']
assert restored_manifest == original_manifest
old_generator = (FRONTIER / 'finish-01/generate.py').read_bytes()
assert meta(old_generator)['git_blob'] == '6f9384f38b2c73c38b9e9f98eff77e28d11d2384'
new_line = b"tail=tail.replace('(codeAt 0) (codeAt 3837) rfl rfl initial_code terminal_code complete_frontier', '(codeAt 0) (codeAt 3837) (by decide +kernel) (by decide +kernel) initial_code terminal_code complete_frontier')\n"
assert generator_b.count(new_line) == 1 and generator_b.replace(new_line, b'') == old_generator
replay = WORK / 'frontier-block-repaired-replay-b3e8'
replay.mkdir(exist_ok=True)
if not (replay / 'project').exists():
    capture = io.StringIO()
    with contextlib.redirect_stdout(capture):
        exec(compile(generator_b, '<source-only endpoint repair reproduction>', 'exec'),
             {'__name__': 'independent_source_replay', '__file__': str(replay / 'generate.py')})
    (HERE / 'complete-source-replay.stdout').write_text(capture.getvalue())
for path, data in sources.items(): assert (replay / 'project' / path).read_bytes() == data
replayed_manifest = load(replay / 'source-manifest.json')
replayed_expected = {k:v for k,v in manifest.items() if k != 'endpoint_repair'}
replayed_expected['source_status'] = 'SOURCE_ONLY'
assert replayed_manifest == replayed_expected
runtime = [
    {'path': str(WS / 'toolchain/lean-4.33.1-linux/bin/lean'), 'bytes': 9024, 'sha256': 'e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550'},
    {'path': str(WS / 'toolchain/lean-4.33.1-linux/bin/leanchecker'), 'bytes': 50896, 'sha256': '84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0'},
    {'path': str(WS / 'h3-inputs/PureNumericDefault.olean'), 'bytes': 9561520, 'sha256': '17d6165e17493bfb30a5eff642ed152c886213d6f3b9c8b9f805c6779833f9b9'},
]
for r in runtime: bound(Path(r['path']).read_bytes(), r)
expected = {
    'init': ['lemmas.H3ResidualF2f3.Composition', 'lemmas.H3SegmentedF2f3.Adapter',
             'lemmas.E1052Session9a73.Frontier', 'PackedPathB3e8', PREFIX + '.Defs', PREFIX + '.InputGuard'],
    'blocks': [PREFIX + f'.Block{i:02d}' for i in range(15)],
    'finish': [PREFIX + '.Final', PREFIX + '.OriginalGuard'],
}
expected_audits = {
    'init': [NS + '.claims_preserve_frontier'] + manifest['input_guard_axiom_names'],
    'blocks': [NS + f'.block{i:02d}' for i in range(15)],
    'finish': manifest['final_axiom_names'] + [NS + '.OriginalGuard.' + n for n in ['position_exact', 'accepted_exact', 'closed_exact']],
}
attempt_dirs = [p for p in sorted(FRONTIER.iterdir()) if p.is_dir() and (p / 'commands.json').exists()]
assert len(attempt_dirs) == 5, 'Every attempt must be explicitly accounted for; inspect additional or failed attempts.'
assert {p.name for p in attempt_dirs} == {'init-01','blocks-01','finish-01','finish-02','finish-03'}
stage_dirs = {load(p / 'result.json')['stage']: p for p in attempt_dirs if (p / 'result.json').is_file()}
assert set(stage_dirs) == set(expected) and len(stage_dirs) == 3
packet, reports, all_commands, all_objects, all_audits = {}, [], [], [], []
for stage in ['init', 'blocks', 'finish']:
    directory = stage_dirs[stage]
    result_b = (directory / 'result.json').read_bytes()
    result = json.loads(result_b)
    commands_b = (directory / 'commands.json').read_bytes()
    commands = json.loads(commands_b)
    assert result['schema'] == 'e1052-row841-compact-block-local-result-v1'
    assert result['session_id'] == SESSION and result['attempt'] == directory.name
    assert result['status'] == 'ALL_REQUESTED_MODULES_STRICTLY_COMPILED_AND_KERNEL_REPLAYED'
    assert result['modules'] == expected[stage]
    assert result['commands'] == len(commands) == 1 + 2 * len(expected[stage])
    assert result['new_row_closures_supplied'] == 0 and result['full_H3_proof'] is False and result['stock_verdict'] is None
    if stage == 'blocks':
        assert result['first_block'] == 0 and result['block_count'] == 15
    labels = ['lean-version']
    for module in expected[stage]: labels += ['compile-' + module, 'kernel-' + module]
    assert [c['label'] for c in commands] == labels
    texts, audits, objects = authenticate_commands(directory, commands, PROJECT)
    assert [a['declaration'] for a in audits] == expected_audits[stage]
    assert audits == result['axiom_reports']
    assert len(texts) == 3 * len(commands)
    stage_manifest = load(directory / 'source-manifest.json')
    assert stage_manifest == (manifest if stage == 'finish' else original_manifest)
    for r in stage_manifest['sources']:
        bound((directory / 'source-snapshot' / r['path']).read_bytes(), r)
    for module in expected[stage]:
        path = module.replace('.', '/') + '.lean'
        assert (directory / 'source-snapshot' / path).read_bytes() == sources[path]
    assert load(directory / 'runtime-and-core-before.json') == load(directory / 'runtime-and-core-after.json') == runtime
    native = load(directory / 'native-object-bindings.json')
    expected_native_count = {'init': 6, 'blocks': 21, 'finish': 23}[stage]
    assert len(native) == len({r['path'] for r in native}) == expected_native_count
    for r in native: bound((PROJECT / r['path']).read_bytes(), r)
    for obj in objects:
        bound((PROJECT / obj['path']).read_bytes(), obj)
        assert any(r['path'] == obj['path'] and r['sha256'] == obj['sha256'] for r in native)
    for p in sorted(directory.rglob('*')):
        if p.is_file():
            b = p.read_bytes()
            text = b.decode('utf-8')
            assert text.encode() == b and '\0' not in text
            packet[directory.name + '/' + p.relative_to(directory).as_posix()] = text
    assert (directory / 'commands.json').read_bytes() == commands_b
    assert (directory / 'result.json').read_bytes() == result_b
    reports.append({'stage': stage, 'attempt': directory.name, 'result': meta(result_b),
                    'commands': len(commands), 'raw_streams': len(texts), 'compile_kernel_pairs': len(objects),
                    'axiom_reports': len(audits), 'native_objects_in_completed_receipt': len(native),
                    'maximum_sampled_group_rss_bytes': max(c['peak_sampled_group_rss_bytes'] for c in commands),
                    'elapsed_command_seconds': sum(c['elapsed_seconds'] for c in commands)})
    all_commands += commands
    all_objects += objects
    all_audits += audits
assert len(all_commands) == 49 and sum(r['raw_streams'] for r in reports) == 147
assert len(all_objects) == len({o['module'] for o in all_objects}) == 23
assert len(all_audits) == len({a['declaration'] for a in all_audits}) == 272

# Preserve and authenticate both failed endpoint elaborations separately. Their
# sorryAx diagnostics are evidence of rejection, never accepted proof evidence.
rejections = []
for name, expected_final, endpoint in [('finish-01', original_final, 'path 120 = none'),
                                       ('finish-02', intermediate_final, 'path 0 = some []')]:
    directory = FRONTIER / name
    assert not (directory / 'result.json').exists()
    failure = load(directory / 'failure.json')
    commands = load(directory / 'commands.json')
    assert len(commands) == 2 and failure['exit_code'] == 1
    assert failure['status'].startswith('REJECTED_')
    authenticate_commands(directory, commands[:1], PROJECT)
    cmd = commands[1]
    assert cmd['index'] == 1 and cmd['status'] == 'failed' and cmd['exit_code'] == 1
    assert cmd['label'] == 'compile-' + PREFIX + '.Final'
    assert cmd['argv'] == ['lean','--trust=0','-M3500','-j1','-DElab.async=false','-DwarningAsError=true','--json','-o',final_path[:-5]+'.olean',final_path]
    assert cmd['timeout_seconds'] == 300 and cmd['rss_limit_mib'] == 3500
    assert cmd['failure_reason'] is None and 0 < cmd['elapsed_seconds'] < 300
    for kind in ['stdout','stderr','resources']:
        bound((directory / cmd[kind]['path']).read_bytes(),cmd[kind])
    assert (directory / cmd['stderr']['path']).read_bytes() == b''
    events = [json.loads(line) for line in (directory / cmd['stdout']['path']).read_bytes().decode().splitlines()]
    errors = [e for e in events if e['severity'] == 'error']
    assert len(errors) == 1 and endpoint in errors[0]['data']
    sorry = [e for e in events if 'sorryAx' in e['data']]
    assert len(sorry) == 3
    assert all(any(NS+'.'+n in e['data'] for n in ['residual_closed','accepted','closed']) for e in sorry)
    stage_manifest = load(directory / 'source-manifest.json')
    for r in stage_manifest['sources']: bound((directory / 'source-snapshot' / r['path']).read_bytes(),r)
    assert (directory / 'source-snapshot' / final_path).read_bytes() == expected_final
    for path,data in sources.items():
        if path != final_path: assert (directory / 'source-snapshot' / path).read_bytes() == data
    assert load(directory / 'runtime-and-core-before.json') == runtime
    for p in sorted(directory.rglob('*')):
        if p.is_file(): packet[name+'/'+p.relative_to(directory).as_posix()] = p.read_bytes().decode()
    rejections.append({'attempt':name,'commands':2,'raw_streams':6,'compile_exit_code':1,
                       'endpoint':endpoint,'source':meta(expected_final),'error':errors[0]['data'],
                       'rejected_sorryAx_diagnostics':3,'separate_kernel_replay_performed':False,
                       'failure_receipt':meta((directory/'failure.json').read_bytes())})

# The final original-literal guards are independently checked against the
# immutable numeric core, including mode, original position and depth.
core = core_b.decode()
rows = [int(x) for x in re.search(r'def sixHoleRows : List Nat := \[([^\]]*)\]', core)[1].replace('\n','').split(',')]
certs = []
for name in ['sixHoles0','sixHoles1']:
    certs += re.findall(r'0x[0-9a-f]+', re.search(r'def ' + name + r' : List Nat := \[([^\]]*)\]', core)[1])
assert len(rows) == len(certs) == 73 and rows[32] == 10321
cell = certs[32]
guard = sources['lemmas/E1052SessionB3e8/Row841Compact/OriginalGuard.lean'].decode()
for literal in [
    f'theorem position_exact : sixHoleRows[32]? = some 10321 ∧ sixHolesCells[32]? = some {cell} := {NS}.position',
    f'theorem accepted_exact : test .sixHoles 10321 {cell} = true := {NS}.accepted',
    f'theorem closed_exact : (searchMode 10321 53 .sixHoles).unresolved = 0 := {NS}.closed']:
    assert literal in guard
defs = sources['lemmas/E1052SessionB3e8/Row841Compact/Defs.lean'].decode()
assert f'def cell : Nat := {cell}' in defs and int(cell,16)%128 == 57
assert '(55, some ⟨2048, [31, 223, 607], WitegForest.Fraction.one⟩)' in defs
assert source_review['total_checked_actions'] == 3837 and source_review['trailing_zero_actions_retained'] == 4
assert source_review['ordered_paths'] == 121 and source_review['complete_original_segment_signatures'] == 120
assert source_review['new_flattened_fragment_bytes'] == 46077
assert manifest['candidate_flattened_bytes_including_unchanged_shared_helpers'] == 46109
assert all((PROJECT / path).read_bytes() == data for path,data in sources.items())
assert (FRONTIER / 'source-manifest.json').read_bytes() == manifest_b

review = {
    'schema': 'e1052-row841-compact-independent-complete-actual-review-v1', 'session_id': SESSION,
    'reviewer': '/root/audit_prs', 'status': 'ALL_120_ORIGINAL_CHECKS_AND_EXACT_ORIGINAL_ROW_CLOSURE_AUTHENTICATED',
    'source_manifest': meta(manifest_b), 'source_review_git_blob': 'cc66ccb24cd7680f07c7ad465236cc76d2476b3b',
    'partial_checkpoint_index_preserved': 'd243a9f2862272725844b52c94b9a330dd6ca9d5',
    'partial_checkpoint_publication_commit': 'ff4954b657ce910fe3db55404a961d6b2a22c1bf',
    'stages': reports, 'all_source_files_bound': 23, 'commands': 49, 'raw_streams': 147,
    'rejected_attempts':rejections,'all_recorded_commands_including_failures':53,
    'all_recorded_raw_streams_including_failures':159,
    'strict_compiles': 23, 'independent_kernel_replays': 23, 'exact_source_position_allowed_axiom_reports': 272,
    'original_target': {'mode':'sixHoles','base':10321,'original_index':32,'search_depth':53,'cut_exponent':57,
                        'certificate_literal_sha256': meta(cell.encode())['sha256']},
    'original_checks':120,'conjunction_blocks':15,'ordered_paths':121,'original_path_pairs':1548,
    'encoded_actions':3833,'trailing_zero_actions_retained':4,'total_checked_actions':3837,
    'exact_literal_position_accepted_closed_guards_verified':True,'final_guard_verified':True,
    'complete_compact_row841_proof_verified':True,
    'source_flattening_fragment_bytes':46109,'flattened_single_file_compilation_verified':False,
    'exact_two_endpoint_proof_only_repair_bytes':32,'all_other_22_Lean_sources_unchanged':True,
    'updated_pure_generator_reproduces_all_23_sources':True,
    'source_budget_note':'Includes unchanged shared helpers and removes only imports; the complete flattened Mathlib/canonical leaf still needs its own gate.',
    'runtime_and_core_rehashed_at_review':runtime,'native_objects':all_objects,
    'allowed_axioms':sorted(ALLOWED),'no_custom_axioms_or_sorry_in_accepted_proof':True,
    'no_unfinished_attempt_or_command_omitted':True,
    'new_Lean_jobs':0,'ref_writes':0,'new_row_closures_supplied':0,'full_H3_proof':False,'stock_verdict':None}
packet.update({'source-manifest.json':manifest_b.decode(),'generate.py':(FRONTIER/'generate.py').read_bytes().decode(),
               'run.py':(FRONTIER/'run.py').read_bytes().decode(),'unchanged-recorder.py':verifier_b.decode(),
               'independent-source-review.json':source_review_b.decode(),
               'independent-source-reviewer.py':(HERE/'review.py').read_bytes().decode(),
               'complete-actual/independent-review.json':js(review).decode(),
               'complete-actual/independent-reviewer.py':Path(__file__).read_bytes().decode(),
               'complete-actual/source-replay.stdout':(HERE/'complete-source-replay.stdout').read_bytes().decode(),
               'complete-actual/published-authentication-functions.py':previous.decode(),
               'complete-actual/runtime-and-core-rechecked.json':js(runtime).decode(),
               'complete-actual/native-object-bindings.json':js(all_objects).decode()})
for path,data in sources.items():packet['sources/'+path]=data.decode()
(HERE/'complete-actual-review.json').write_bytes(js(review))
(HERE/'complete-packet-files.json').write_text(json.dumps(packet,ensure_ascii=True,sort_keys=True,separators=(',',':'))+'\n')
(HERE/'complete-packet-file-index.json').write_bytes(js({p:meta(t.encode()) for p,t in packet.items()}))
print(json.dumps({k:v for k,v in review.items() if k not in ['native_objects','runtime_and_core_rehashed_at_review']},indent=2))
