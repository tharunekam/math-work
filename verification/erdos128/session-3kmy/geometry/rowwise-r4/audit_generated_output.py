#!/usr/bin/env python3
"""Bounded independent source/data audit. This script does not invoke Lean."""
from pathlib import Path
import ast
import hashlib
import json
import re
import subprocess

ROOT = Path('/workspace/scratch/40f6322d81f9')
REPO = ROOT / 'math-work'
DRAFT = ROOT / 'heavy-mesh-r4-full-candidate-draft'
SOURCE = '411383407e561f496c539e034d7542f10d30d556'
TREE = 'a0b90431c2d1374cdb21fc1510a58064c754904c'
MANIFEST = 'verification/erdos128/session-3kmy/geometry/source-manifest.json'


def binding(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}


def git(*args):
    return subprocess.check_output(['git', '-C', str(REPO), *args])


def vector(text):
    assert re.fullmatch(r'[0-9, \[\]]+', text)
    value = ast.literal_eval(text)
    assert isinstance(value, list)
    return value


def header(text, name):
    match = re.search(r'(?m)^(?:private )?theorem ' + re.escape(name) + r'\b', text)
    assert match, name
    return text[match.start():text.index(':= by', match.end())]


def definition(text, name):
    match = re.search(r'(?m)^(?:private )?def ' + re.escape(name) + r'\b[^\n]*(?:\n  [^\n]+)?', text)
    assert match, name
    return match.group()


def append_tree(names):
    return names[0] if len(names) == 1 else '(' + names[0] + ' ++ ' + append_tree(names[1:]) + ')'


assert git('rev-parse', SOURCE + '^{tree}').decode().strip() == TREE
upload = json.loads((DRAFT / 'blob-upload-map.json').read_bytes())
assert len(upload['blobs']) == 10
for row in upload['blobs']:
    actual = binding(Path(row['local']).read_bytes())
    assert actual == {key: row[key] for key in actual}
    assert row['sha'] == actual['git_blob']

old_manifest = json.loads(git('show', SOURCE + ':' + MANIFEST))
new_manifest = json.loads((DRAFT / 'source-manifest-candidate.json').read_bytes())
old_entries = old_manifest['modules'] + [old_manifest['contract']]
new_entries = new_manifest['modules'] + [new_manifest['contract']]
assert len(old_entries) == len(new_entries) == 58
assert len({e['module'] for e in old_entries}) == 58
old_sources = {}
for entry in old_entries:
    raw = git('show', SOURCE + ':' + entry['path'])
    assert binding(raw) == {key: entry[key] for key in binding(raw)}
    old_sources[entry['module']] = raw.decode()
changed = [a['module'] for a, b in zip(old_entries, new_entries) if a != b]
assert changed == ['HeavyMesh']
restored_manifest = json.loads(json.dumps(new_manifest))
for i, entry in enumerate(restored_manifest['modules']):
    if entry['module'] == 'HeavyMesh':
        restored_manifest['modules'][i] = next(x for x in old_entries if x['module'] == 'HeavyMesh')
assert restored_manifest == old_manifest

candidate_raw = (DRAFT / 'HeavyMesh.lean').read_bytes()
candidate = candidate_raw.decode()
old = old_sources['HeavyMesh']
new_entry = next(e for e in new_entries if e['module'] == 'HeavyMesh')
assert binding(candidate_raw) == {key: new_entry[key] for key in binding(candidate_raw)}
assert candidate.startswith(old[:old.index('private def linkedRows00_3kmy')])
assert candidate[candidate.index('\ntheorem heavy_mesh '):] == old[old.index('\ntheorem heavy_mesh '):]
theorems = re.findall(r'(?m)^(?:private )?theorem (\w+)', old)
assert all(header(candidate, name) == header(old, name) for name in theorems)
for name in ['topDen', 'topNum', 'assignments'] + [f'linked{kind}{i:02d}_3kmy' for i in range(11) for kind in ['Rows', 'Keys']]:
    assert definition(candidate, name) == definition(old, name), name
for pattern in [r'^import .*$', r'^set_option .*$']:
    assert re.findall(pattern, candidate, re.M) == re.findall(pattern, old, re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*(?:unsafe\s+)?axiom\b', candidate, re.M)

data = json.loads((DRAFT / 'all1006-witness-data.json').read_bytes())
records = data['records']
assert len(records) == 1006
assignments = vector(re.search(r'^def assignments : List \(Fin 1006\) := #([^\n]+)\.toList$', old, re.M)[1])
assert sorted(assignments) == list(range(1006))
cell_text = re.search(r'^def cellArray : Array \(X → U\) := #([^\n]+)$', old_sources['ArchivedMesh'], re.M)[1]
cells = vector(cell_text.replace('![', '['))
assert len(cells) == 1006
for i, record in enumerate(records):
    assert record['row_index'] == i and record['assignment'] == assignments[i]
    key = assignments[i]
    assert record['archived_cell'] == cells[key]
    assert len(record['row']) == len(record['columns']) == len(cells[key]) == 10
    assert all(cells[key][j] == value for j, value in zip(record['columns'], record['row']))
    vec = lambda xs: '![' + ', '.join(map(str, xs)) + ']'
    assert f'private def linkedRow{i:04d}_3kmy : Fin 10 → U := {vec(record["row"])}\n' in candidate
    assert f'private def linkedColumns{i:04d}_3kmy : Fin 10 → X := {vec(record["columns"])}\n' in candidate
    assert f'archived ({key} : Fin 1006) = ({vec(cells[key])} : X → U) := by\n  rfl' in candidate
    assert f'(head := linkedRow{i:04d}_members_3kmy)' in candidate

blocks = [b for c in data['chunks'] for b in c['blocks']]
assert len(blocks) == 68 and all(1 <= b['rows'] <= 16 for b in blocks)
assert [i for b in blocks for i in range(b['row_start'], b['row_stop'])] == list(range(1006))
for chunk in data['chunks']:
    n = chunk['chunk']
    for kind, field in [('Rows', 'rows_definition'), ('Keys', 'keys_definition')]:
        expected = append_tree([b[field] for b in chunk['blocks']])
        assert f'private theorem linked{kind}ToBlocks{n:02d}_3kmy :\n    linked{kind}{n:02d}_3kmy =\n      {expected} := by\n  rfl' in candidate
counts = {
    'archive_equalities': len(re.findall(r'^private theorem linkedCell\d{4}_eq_3kmy', candidate, re.M)),
    'membership_theorems': len(re.findall(r'^private theorem linkedRow\d{4}_members_3kmy', candidate, re.M)),
    'blocks': len(re.findall(r'^private theorem linkedBlock\d{2}_\d{2}_3kmy', candidate, re.M)),
    'chunks': len(re.findall(r'^private theorem linkedChunk\d{2}_3kmy', candidate, re.M)),
    'explicit_cons': candidate.count('    exact linked_cons_of_members_3kmy\n'),
    'explicit_append': candidate.count('    exact W160RouterFinal.links_append\n')}
assert counts == {'archive_equalities': 1006, 'membership_theorems': 1006, 'blocks': 68, 'chunks': 11, 'explicit_cons': 1006, 'explicit_append': 67}
assert candidate.count('(U := U) (K := Fin 1006) (n := 10) (archived := archived)') == 1073
assert candidate.count('  rewrite [out884_chunks_3kmy, assignments_chunks_3kmy]\n  simp only [List.append_assoc]') == 1
assert candidate.count('simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.append_assoc]') == 2
assert candidate.count('simp only [List.map_append, List.map_map, Function.comp_def, List.append_assoc]') == 1

report = {
    'schema_version': 1, 'kind': 'E128_R4_OWNER_PREACTIVATION_SOURCE_AUDIT',
    'session_id': 'sess-20261214-0602-3kmy', 'status': 'passed_static_only',
    'base_commit': SOURCE, 'base_tree': TREE,
    'candidate': binding(candidate_raw), 'manifest': binding((DRAFT / 'source-manifest-candidate.json').read_bytes()),
    'upload_map': binding((DRAFT / 'blob-upload-map.json').read_bytes()),
    'audit_script': binding(Path(__file__).read_bytes()),
    'actual_checks': {'all_ten_uploaded_local_bindings_rehashed': True, 'all_58_original_sources_rehashed_from_exact_commit': True,
        'only_HeavyMesh_manifest_binding_changed': True, 'all_original_theorem_headers_exact': len(theorems),
        'all_original_imports_options_assignments_topData_chunkDefs_exact': True, 'entire_heavy_mesh_endpoint_suffix_exact': True,
        'all_1006_cell_literals_equal_exact_original_archive': True, 'all_10060_column_equations_true': True,
        'all_1006_candidate_row_and_column_definitions_match_bound_data': True, 'block_cover_is_disjoint_ordered_and_complete': True,
        'all_22_chunk_block_equalities_explicitly_right_nested': True, 'all_1073_composition_applications_pin_U_K_n_archived': True,
        'escape_token_screen_passed': True},
    'actual_counts': counts,
    'specific_runtime_unknowns': ['Routing-only rfl normalizes up to 186 concrete rows in one chunk; this is larger than the four-row sample and has no actual r4 timing/RSS result yet.',
        'The single module retains 1006 row proofs and 1153 typed local tails; block size16 bounds local composition, not total environment storage. Object-size/RSS scaling is unmeasured.',
        'The three repaired out884 structural simp sites follow the accepted prototype pattern, but the exact 11-chunk proof has not yet compiled.'],
    'no_concrete_correctness_blocker_found': True,
    'activation_checklist': ['Use proof blob3cbb5398 and manifest785096c4 together; re-read exact new commit/tree before freezing.',
        'Preserve all other57 source bindings, historical54 accepted basis objects, runtime pins, strict argv and separate kernel gates.',
        'Exact prefix results are partial diagnostics; require original full HeavyMesh compile, separate kernel, and named RouterFinal.finish/heavy_mesh recursive axiom audit.',
        'Keep original linked/heavy_mesh type guards and full final donor/endpoint verifier mandatory; no prefix or finite-data result replaces them.',
        'Record source/object/runtime/command/stream hashes plus measured RSS and time, and label the generator reviews as generation-time source-only evidence.'],
    'historical_metadata_note': 'The immutable generation review says the corrected prototype is pending. That was its creation-time status, not a contradiction of the subsequently reported successful run49276571445. Preserve the original review and attach authenticated new evidence separately.',
    'Lean_executions': 0, 'kernel_executions': 0, 'proof_source_edits': False, 'git_ref_changes': False}
raw = (json.dumps(report, indent=2, ensure_ascii=False) + '\n').encode()
target = DRAFT / 'owner-preactivation-review.json'
target.write_bytes(raw)
print(json.dumps({'review': str(target), **binding(raw), 'counts': counts, 'result': 'passed_static_only'}, indent=2))
