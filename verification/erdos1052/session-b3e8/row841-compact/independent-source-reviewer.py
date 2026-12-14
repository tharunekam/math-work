#!/usr/bin/env python3
"""Independent source-only Row841 compaction review; never starts Lean."""
import collections
import contextlib
import hashlib
import io
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
OWNED = WORK / 'frontier-block-b3e8'
OLD = WORK / 'packed-path-b3e8'
PROJECT = OWNED / 'project'
DIR = PROJECT / 'lemmas/E1052SessionB3e8/Row841Compact'
NS = 'E1052SessionB3e8.Row841Compact'
MODULE = 'lemmas.E1052SessionB3e8.Row841Compact'
SESSION = 'sess-20261214-0606-b3e8'

def meta(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}

def bound(data, record):
    actual = meta(data)
    for key in ['bytes', 'sha256', 'git_blob']:
        if key in record:
            assert actual[key] == record[key], (key, actual[key], record[key])

manifest_bytes = (OWNED / 'source-manifest.json').read_bytes()
manifest = json.loads(manifest_bytes)
assert manifest['source_status'] == 'SOURCE_ONLY'
assert manifest['original_source_tree'] == 'f618ac04225941cb3d7c8375b7378f9a0b391474'
assert manifest['new_row_closures_supplied'] == 0 and manifest['full_H3_proof'] is False
sources = {r['path']: (PROJECT / r['path']).read_bytes() for r in manifest['sources']}
for record in manifest['sources']:
    bound(sources[record['path']], record)
assert len(sources) == 23
assert meta(sources['PackedPathB3e8.lean'])['git_blob'] == '2693722e91f82e4dbf1d5756dffa1cde428e29f0'
for name, path, expected in [
    ('Composition.lean', 'lemmas/H3ResidualF2f3/Composition.lean', '99f5e92b51879b5abea45d88790fe29eb2442891'),
    ('Adapter.lean', 'lemmas/H3SegmentedF2f3/Adapter.lean', 'e39ffdc48eb1df5529125e4c224eaedcd7fee6df'),
    ('Frontier.lean', 'lemmas/E1052Session9a73/Frontier.lean', 'abcd3b5449d3753f9397d489e11dfb6057868ea1')]:
    assert sources[path] == (OLD / 'inputs' / name).read_bytes()
    assert meta(sources[path])['git_blob'] == expected

original_b = (OLD / 'inputs/Row841Checkpoints.lean').read_bytes()
assert meta(original_b)['git_blob'] == '049bd13293b9cd29fb4310c258c07a6c5ad9a99f'
original = original_b.decode()
tree = json.loads((OLD / 'inputs/row841-tree.json').read_bytes())
assert tree['sha'] == manifest['original_source_tree']
entries = {e['path']: e for e in tree['tree']}
original_files = {}
for record in manifest['source_inputs']:
    data = (OLD / 'inputs/row841' / record['path']).read_bytes()
    bound(data, record)
    assert meta(data)['git_blob'] == entries[record['path']]['sha']
    assert len(data) == entries[record['path']]['size']
    original_files[record['path']] = data.decode()
assert len(original_files) == 19
assert meta(original_files['Final.lean'].encode())['git_blob'] == '5453481b20b9361dd9622a73a7e59a9a0c9c61de'

defs = (DIR / 'Defs.lean').read_bytes().decode()
cell = re.search(r'^def cell : Nat := (0x[0-9a-f]+)$', original, re.M)[1]
constants = original[original.index('def cell : Nat :='):original.index('def path000')]
assert defs[defs.index('def cell : Nat :='):defs.index('def pathData')] == constants
assert '(55, some ⟨2048, [31, 223, 607], WitegForest.Fraction.one⟩)' in constants
assert 'WitegForest.makeConfig 10321 53 .sixHoles' in constants
core_b = (WORK.parent / 'h3-inputs/PureNumericDefault.lean').read_bytes()
assert meta(core_b)['git_blob'] == '900aa63f3c5c4f730f6bd0cf57e7bcab624fd965'
core = core_b.decode()
original_rows = [int(x) for x in re.search(r'def sixHoleRows : List Nat := \[([^\]]*)\]', core).group(1).replace('\n', '').split(',')]
original_cells = []
for name in ['sixHoles0', 'sixHoles1']:
    original_cells += re.findall(r'0x[0-9a-f]+', re.search(r'def ' + name + r' : List Nat := \[([^\]]*)\]', core).group(1))
assert len(original_rows) == len(original_cells) == 73
assert original_rows[32] == 10321 and original_cells[32] == cell
assert int(cell, 16) % 128 == 57

# Independently parse the original ordered pair lists and decode the new Nat
# list. No inherited proposed path theorem is trusted to establish equality.
literal_paths = dict(re.findall(r'^def path(\d{3}) : Option E1052Session9a73.Path := (.*)$', original, re.M))
path_data = re.search(r'def pathData : List Nat := \[([^\]]*)\]', defs)[1]
packed_values = [int(x.strip(), 0) for x in path_data.split(',')]
assert len(literal_paths) == len(packed_values) == 121
assert packed_values[0] == 1 and packed_values[-1] == 0
pair_count, maximum_depth = 0, 0
for i, value in enumerate(packed_values):
    literal = literal_paths[f'{i:03d}']
    if literal == 'none':
        expected = None
    else:
        assert literal.startswith('some [') and literal.endswith(']')
        expected = [(int(a), int(b)) for a, b in re.findall(r'\((\d+),(\d+)\)', literal)]
        pair_count += len(expected)
        maximum_depth = max(maximum_depth, len(expected))
        assert all(a == 1 and 0 <= b <= 15 for a, b in expected)
    if value == 0:
        actual = None
    else:
        digits = format(value, 'x')
        assert digits[0] == '1'
        actual = [(1, int(d, 16)) for d in reversed(digits[1:])]
    assert actual == expected, i
assert pair_count == 1548 and maximum_depth == 21
assert 'E1052SessionB3e8.PackedPath.decode (pathData.getD i 0)' in defs
assert 'def steps (i : Nat) : Nat := min (32 * i) 3837' in defs
assert 'def fuel (i : Nat) : Nat := steps (i + 1) - steps i' in defs
assert 'def check (i : Nat) : Bool :=\n  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut\n    (fuel i) root (path i) (codeAt (steps i))\n    (path (i + 1)) (codeAt (steps (i + 1)))' in defs
assert 'def Claims (first : Nat) : Nat → Prop\n  | 0 => True\n  | count + 1 => check first = true ∧ Claims (first + 1) count' in defs

# Exact original action interval signatures, without assuming regular spacing.
pattern = re.compile(r'theorem checked(\d{3})\s*:\s*checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 \.sixHoles cut (\d+) root\s+path(\d{3}) \(codeAt (\d+)\) path(\d{3}) \(codeAt (\d+)\) = true := by decide \+kernel')
segments = {}
for path, data in original_files.items():
    for match in pattern.finditer(data):
        i, fuel, start_path, start, end_path, finish = map(int, match.groups())
        assert i not in segments and start_path == i and end_path == i + 1
        segments[i] = {'fuel': fuel, 'start': start, 'finish': finish, 'source': path}
assert set(segments) == set(range(120))
assert segments == {int(k): v for k, v in manifest['original_segments'].items()}
assert sum(v['fuel'] for v in segments.values()) == 3837
for i, record in segments.items():
    assert record['start'] == min(32 * i, 3837)
    assert record['finish'] == min(32 * (i + 1), 3837)
    assert record['fuel'] == record['finish'] - record['start']
    if i:
        assert segments[i - 1]['finish'] == record['start']
word, opcodes = int(cell, 16) >> 7, []
while word:
    if word & 1:
        opcodes.append(8)
        word >>= 1
    else:
        opcodes.append(1 if word & 2 else 0)
        word >>= 2
assert len(opcodes) == 3833 and opcodes[-1] != 0
trailing_zero_count = sum(v['fuel'] for v in segments.values()) - len(opcodes)
assert trailing_zero_count == 4

guard = (DIR / 'InputGuard.lean').read_bytes().decode()
guard_names = []
for i in range(121):
    name = f'path{i:03d}_exact'
    assert f'theorem {name} : path {i} = {literal_paths[f"{i:03d}"]} := by decide +kernel\n#print axioms {name}\n' in guard
    guard_names.append(NS + '.InputGuard.' + name)
for i in range(120):
    record, name = segments[i], f'parameters{i:03d}_exact'
    statement = f'theorem {name} : steps {i} = {record["start"]} ∧ steps {i+1} = {record["finish"]} ∧ fuel {i} = {record["fuel"]} := by decide +kernel\n#print axioms {name}\n'
    assert statement in guard
    guard_names.append(NS + '.InputGuard.' + name)
assert f'theorem cell_exact : cell = {cell} := rfl\n#print axioms cell_exact\n' in guard
guard_names.append(NS + '.InputGuard.cell_exact')
assert guard_names == manifest['input_guard_axiom_names'] and len(guard_names) == 242

block_sources = []
for i in range(15):
    data = (DIR / f'Block{i:02d}.lean').read_bytes().decode()
    assert re.findall(r'^import (.+)$', data, re.M) == [MODULE + '.Defs']
    assert re.findall(r'^theorem (\w+)', data, re.M) == [f'block{i:02d}']
    assert f'theorem block{i:02d} : Claims {8*i} 8 := by\n  repeat\' apply And.intro\n  all_goals first | exact True.intro | decide +kernel' in data
    block_sources.append(data)
final = (DIR / 'Final.lean').read_bytes().decode()
old_final = original_files['Final.lean']
support = old_final[old_final.index('private theorem finish_frontier'):old_final.index('/-- Every segment participates')]
assert final.count(support) == 1
old_tail = old_final[old_final.index('theorem residual_closed :'):old_final.index('\nend E1052Session9a73.Row841')]
assert final.count(old_tail.replace('path000', '(path 0)').replace('path120', '(path 120)')) == 1
assert re.findall(r'^import (.+)$', final, re.M) == [MODULE + f'.Block{i:02d}' for i in range(15)]
chain = re.findall(r'claims_preserve_frontier (\d+) 8 block(\d{2})', final)
assert chain == [(str(8*i), f'{i:02d}') for i in range(15)]
assert 'theorem complete_frontier : R (path 0) (codeAt (steps 0)) =\n    R (path 120) (codeAt (steps 120)) := by' in final
assert 'theorem closed : (searchMode 10321 53 .sixHoles).unresolved = 0 :=' in final
assert 'single .sixHoles 10321 cell accepted' in final
final_guard = (DIR / 'OriginalGuard.lean').read_bytes().decode()
for statement in [
    f'theorem position_exact : sixHoleRows[32]? = some 10321 ∧ sixHolesCells[32]? = some {cell} := {NS}.position',
    f'theorem accepted_exact : test .sixHoles 10321 {cell} = true := {NS}.accepted',
    f'theorem closed_exact : (searchMode 10321 53 .sixHoles).unresolved = 0 := {NS}.closed']:
    assert statement in final_guard
assert re.findall(r'^theorem (\w+)', final_guard, re.M) == ['position_exact', 'accepted_exact', 'closed_exact']
for path, data in sources.items():
    assert not re.search(r'\b(?:sorry|admit|axiom|unsafe)\b', data.decode()), path

# Re-execute only the read-only-input Python source generator in an owned fresh
# output directory. It emits Lean text but does not execute or validate Lean.
generator_b = (OWNED / 'generate.py').read_bytes()
replay_dir = HERE / 'generator-replay'
replay_dir.mkdir(exist_ok=True)
replay = {'__name__': 'independent_generation_replay', '__file__': str(HERE / 'generate.py')}
if not (HERE / 'project').exists():
    capture = io.StringIO()
    with contextlib.redirect_stdout(capture):
        exec(compile(generator_b, '<source-only generator replay>', 'exec'), replay)
    (HERE / 'generator-replay.stdout').write_text(capture.getvalue())
reproduced_manifest = json.loads((HERE / 'source-manifest.json').read_bytes())
assert reproduced_manifest == manifest
for path, data in sources.items():
    assert (HERE / 'project' / path).read_bytes() == data
assert (OWNED / 'source-manifest.json').read_bytes() == manifest_bytes

def flat(data):
    return ''.join(line for line in data.decode().splitlines(keepends=True) if not line.startswith('import ')).encode()

candidate_paths = ['PackedPathB3e8.lean', 'lemmas/E1052SessionB3e8/Row841Compact/Defs.lean']
candidate_paths += [f'lemmas/E1052SessionB3e8/Row841Compact/Block{i:02d}.lean' for i in range(15)]
candidate_paths += ['lemmas/E1052SessionB3e8/Row841Compact/Final.lean']
shared_paths = ['lemmas/H3ResidualF2f3/Composition.lean', 'lemmas/H3SegmentedF2f3/Adapter.lean', 'lemmas/E1052Session9a73/Frontier.lean']
new_flat = sum(len(flat(sources[p])) for p in candidate_paths)
shared_flat = sum(len(flat(sources[p])) for p in shared_paths)
assert sum(len(sources[p]) for p in candidate_paths) == manifest['candidate_bytes_excluding_shared_frontier_residual_helpers'] == 23915
assert new_flat == manifest['candidate_flattened_bytes_excluding_shared_helpers'] == 22296
assert new_flat + shared_flat == manifest['candidate_flattened_bytes_including_unchanged_shared_helpers'] == 46077
old_fragment = (OLD / 'Row841PackedFlatteningFragmentB3e8.lean').read_bytes()
assert meta(old_fragment)['git_blob'] == 'd9c7833c87126e24522becddab25dcf86dca1039'
assert len(old_fragment) == 102725
report = {
    'schema': 'e1052-row841-compact-independent-source-review-v1', 'session_id': SESSION,
    'reviewer': '/root/audit_prs', 'status': 'SOURCE_CORRESPONDENCE_AND_BUDGET_PASSED_LEAN_GATE_SEPARATE',
    'manifest': meta(manifest_bytes), 'generator': meta(generator_b), 'exact_reproduced_sources': manifest['sources'],
    'original_source_tree': tree['sha'], 'original_checkpoints': meta(original_b),
    'original_source_files_bound': len(original_files), 'exact_original_row': {'mode': 'sixHoles', 'index': 32, 'base': 10321, 'search_depth': 53, 'cut_exponent': 57},
    'ordered_paths': 121, 'original_pairs': pair_count, 'maximum_path_length': maximum_depth,
    'complete_original_segment_signatures': 120, 'exact_input_guard_theorems': 242,
    'original_encoded_actions': len(opcodes), 'encoded_action_counts': dict(collections.Counter(opcodes)),
    'trailing_zero_actions_retained': trailing_zero_count, 'total_checked_actions': 3837,
    'conjunction_blocks': 15, 'checks_per_block': 8, 'all_original_checks_partitioned_once': True,
    'unchanged_cell_cut_code_root_residual_definitions': True,
    'unchanged_finish_and_semantic_closed_chain_except_path_references': True,
    'exact_literal_position_accepted_closed_guards': True,
    'pure_generator_reproduced_all_23_source_files': True,
    'old_flattened_fragment_bytes': len(old_fragment), 'new_flattened_fragment_bytes': new_flat + shared_flat,
    'fragment_saving_bytes': len(old_fragment) - new_flat - shared_flat,
    'shared_helpers_already_included_bytes': shared_flat,
    'verification_only_input_guard_bytes': len((DIR / 'InputGuard.lean').read_bytes()),
    'verification_only_original_guard_bytes': len((DIR / 'OriginalGuard.lean').read_bytes()),
    'verified_integrated_prefix_bytes': 458717, 'prefix_plus_fragment_bytes': 458717 + new_flat + shared_flat,
    'headroom_before_other_rows_and_assembly_bytes': 524288 - 458717 - new_flat - shared_flat,
    'scope_note': 'Exact source-only flattening arithmetic removes only import lines; final single-file elaboration and full-row kernel gates are separate. This review does not independently authenticate the historical peer Row841 run.',
    'new_Lean_jobs': 0, 'ref_writes': 0, 'new_row_closures_supplied': 0,
    'full_H3_proof': False, 'stock_verdict': None,
}
(HERE / 'review.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps({k:v for k,v in report.items() if k != 'exact_reproduced_sources'}, indent=2, sort_keys=True))
