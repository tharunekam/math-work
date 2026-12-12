"""Independent Group0 source review; sess-20261211-2255-82f0.

Read-only proof inspection. Writes only this review's report and manifest.
Does not run the source generator, Lean, a gate, or a Git mutation.
"""
from pathlib import Path
from datetime import datetime, timezone
import base64
import difflib
import hashlib
import json
import os
import re
import subprocess

ROOT = Path('/workspace/scratch/91ecf0fdc17d')
REPO = ROOT / 'proofscope-e107-82f0'
HERE = Path(__file__).resolve().parent
SCOPE = HERE.parent
SOURCE = 'lemmas/E107Session82f0/PacketGroups/Group0'
CLAIM = 'd9a85d3d936d4652160423d98500377da0846ac5'
SESSION = 'sess-20261211-2255-82f0'
CANONICAL = 'OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H1_R2'
INTERMEDIATE = CANONICAL + '_H1_R1'

def fp(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}

def identity(row):
    return {key: row[key] for key in ('bytes', 'sha256', 'git_blob')}

def end_comment(data, position):
    assert data[position:position + 2] == b'/-'
    depth, index = 1, position + 2
    while depth:
        assert index < len(data)
        pair = data[index:index + 2]
        if pair == b'/-':
            depth += 1
            index += 2
        elif pair == b'-/':
            depth -= 1
            index += 2
        else:
            index += 1
    return index

def code_only(data):
    output, index = bytearray(), 0
    while index < len(data):
        if data[index:index + 2] == b'/-':
            index = end_comment(data, index)
            output.extend(b' ')
        elif data[index:index + 2] == b'--':
            stop = data.find(b'\n', index)
            index = len(data) if stop < 0 else stop
        else:
            output.append(data[index])
            index += 1
    return bytes(output)

repair_bytes = (SCOPE / 'leaf-source-repair/repair.json').read_bytes()
assert fp(repair_bytes)['sha256'] == '7256ed037a13da68f6b77b29cf90089d892e30248d6b040dff32abd07cbf148a'
repair = json.loads(repair_bytes)
assert repair['claim_commit'] == CLAIM and repair['session_id'] == SESSION
assert repair['original_source_commit'] == 'b6e1c930043bbd5dbd883a7db46735e5ce6b2135'
manifest_bytes = (REPO / repair['source_manifest']['path']).read_bytes()
assert fp(manifest_bytes) == identity(repair['source_manifest'])
assert fp(manifest_bytes)['sha256'] == 'd7aa54f2ded720e4b9a18b2f5042006c090507c97bbfa52a674ae83ff45aa1b6'
rows = {row['id']: row for row in json.loads(manifest_bytes)['files']}
observations_bytes = (HERE / 'original-baseline/original-source-review.json').read_bytes()
assert fp(observations_bytes)['sha256'] == '822f53797184c533b6afd38c39378237d35a54366c102d288995e5f6d93026fb'
observations = json.loads(observations_bytes)
originals = {}
for row in observations['files']:
    data = (ROOT / 'e107-group0-preflight-82f0/originals' / (row['id'] + '.lean')).read_bytes()
    assert fp(data) == row['actual']
    for original_path in (rows[row['id']]['source_path'], rows[row['id']]['original_source_path']):
        native = subprocess.run(['git', 'show', repair['original_source_commit'] + ':' + original_path], cwd=REPO,
                                env={**os.environ, 'GIT_NO_LAZY_FETCH': '1'}, capture_output=True, check=True).stdout
        assert native == data
    originals[row['id']] = data
assert set(originals) == {'leaf00', 'leaf01', 'leaf02'}
readonly = []
for row in repair['read_only_prerequisites']:
    data = (REPO / row['path']).read_bytes()
    frozen = subprocess.run(['git', 'show', CLAIM + ':' + row['path']], cwd=REPO,
                            env={**os.environ, 'GIT_NO_LAZY_FETCH': '1'}, capture_output=True, check=True).stdout
    assert data == frozen and fp(data) == identity(row)
    readonly.append({'path': row['path'], **fp(data), 'native_claim_bytes_equal': True})
assert len(readonly) == 2

reviewed, fixed, patches = [], {}, []
for number in (0, 1, 2):
    key = 'leaf' + f'{number:02d}'
    original = originals[key]
    assert fp(original) == rows[key]['original']
    path = SOURCE + '/Leaf' + f'{number:02d}' + '.lean'
    data = (REPO / path).read_bytes()
    insertion = original.index(b'/-') + 2
    assert insertion == 96
    assert data == original[:insertion] + b'!' + original[insertion:]
    assert data[:insertion] + data[insertion + 1:] == original
    assert ('theorem OMA.solution : ' + INTERMEDIATE + '.H' + str(number + 1) + ' := by').encode() in data
    assert b'No external computation is an axiom.' in data[:end_comment(data, data.index(b'/-!'))]
    fixed[number] = (path, data)
    reviewed.append({'path': path, **fp(data), 'role': 'unchanged-original-with-one-module-doc-marker',
                     'original': fp(original), 'insertion_offset': insertion, 'inverse_exact': True})
    patches.append(''.join(difflib.unified_diff(original.decode().splitlines(True), data.decode().splitlines(True),
                                               fromfile=rows[key]['source_path'], tofile=path, n=0)))

for number in (0, 1, 2):
    path = SOURCE + '/Validation/Leaf' + f'{number:02d}' + '.lean'
    source_path, data = fixed[number]
    wrapped = (REPO / path).read_bytes()
    namespace = 'E107Group0Leaf' + f'{number:02d}' + '_82f0'
    cut = end_comment(data, data.index(b'/-!'))
    prefix, suffix = ('\nnamespace ' + namespace + '\n').encode(), ('\nend ' + namespace + '\n').encode()
    assert cut == 744 and len(prefix) + len(suffix) == 60
    assert wrapped == data[:cut] + prefix + data[cut:] + suffix
    assert wrapped[:cut] + wrapped[cut + len(prefix):-len(suffix)] == data
    original_code = code_only(data)
    assert not re.search(rb'^\s*(namespace|end|section|open|export|variable)\b', original_code, re.M)
    assert re.findall(rb'^import (.+)$', original_code, re.M) == [rows['leaf' + f'{number:02d}']['imports'][0].encode()]
    reviewed.append({'path': path, **fp(wrapped), 'role': 'validation-only-namespace-delimiters',
                     'source_path': source_path, 'source': fp(data), 'namespace': namespace,
                     'inserted_bytes': 60, 'insertion_offset': cut, 'inverse_exact': True,
                     'literal_target': INTERMEDIATE + '.H' + str(number + 1),
                     'new_theorem_name': namespace + '.OMA.solution'})
    patches.append(''.join(difflib.unified_diff(data.decode().splitlines(True), wrapped.decode().splitlines(True),
                                               fromfile=source_path, tofile=path, n=0)))

# The original reducer is read-only: this claim contains no reducer or closure.
original_reducer = (ROOT / 'e107-group0-preflight-82f0/originals/reduction01.lean').read_bytes()
assert fp(original_reducer) == rows['reduction01']['original']
reducer_observation_bytes = (HERE / 'original-baseline/reducer01-remote-readonly.json').read_bytes()
assert fp(reducer_observation_bytes)['sha256'] == 'bbc3f3c5b0ea8dc5266e7889de81ff5aae1f17140f6134762e61d409a7d91957'
reducer_observation = json.loads(reducer_observation_bytes)
assert reducer_observation['source_commit'] == repair['original_source_commit']
assert reducer_observation['path'] == rows['reduction01']['source_path']
assert fp(original_reducer) == reducer_observation['actual']
assert reducer_observation['preflight_exact_bytes'] is True
expected_definitions = [
    'def H1 : Prop := ∀ i : Nat, 0 ≤ i → i < 101 → RawRefuted i',
    'def H2 : Prop := ∀ i : Nat, 101 ≤ i → i < 133 → RawRefuted i',
    'def H3 : Prop := ∀ i : Nat, 133 ≤ i → i < 163 → RawRefuted i',
]
for definition in expected_definitions:
    assert definition.encode() in original_reducer
assert ('theorem main : H1 → H2 → H3 → ' + CANONICAL + '.H1 := by').encode() in original_reducer
assert repair['closure_written'] is False
assert not (REPO / SOURCE / 'Validation/CloseGroup.lean').exists()
assert not (SCOPE / 'gate').exists()
assert not (REPO / '.github/workflows/e107-packet-group0-82f0.yml').exists()
assert ''.join(patches).encode() == (SCOPE / 'leaf-source-repair/source.patch').read_bytes()
assert {str(path.relative_to(REPO)) for path in (REPO / SOURCE).rglob('*.lean')} == {row['path'] for row in reviewed}
for row in reviewed:
    raw = (REPO / row['path']).read_bytes()
    corresponding = next(item for item in repair['written_sources'] if item['path'] == row['path'])
    assert fp(raw) == identity(corresponding)
    assert len(raw) <= 524288
    code = code_only(raw)
    assert b'"' not in code and not re.search(rb'\b(?:sorry|admit|axiom|native_decide|unsafe)\b', code)

report = {'schema': 'e107-group0-independent-source-review-v1', 'session_id': SESSION,
          'observed_utc': datetime.now(timezone.utc).isoformat(), 'claim_commit': CLAIM,
          'status': 'SOURCE_ONLY_REVIEW_PASS_PENDING_HOSTED_GATES',
          'repair_record': fp(repair_bytes), 'exact_root_source_patch': fp((SCOPE / 'leaf-source-repair/source.patch').read_bytes()),
          'independent_original_observations': fp(observations_bytes), 'source_manifest': fp(manifest_bytes),
          'six_new_sources': reviewed, 'readonly_native_claim_bindings': readonly,
          'module_doc_insertions_only_for_original_leaves': True,
          'wrapper_inverse_preserves_every_original_proof_data_credit_byte': True,
          'original_reducer_read_only': fp(original_reducer), 'original_reducer_observation': fp(reducer_observation_bytes), 'original_leaf_alias_definitions': expected_definitions,
          'reducer_closure_and_gate_excluded': True, 'six_source_scope': 'Only original leaf00/01/02 and their separate namespace wrappers.',
          'raw_credit_comment_axiom_word_preserved': True, 'six_files_within_524288_bytes': True,
          'new_lean_execution': False, 'source_or_gate_modified_by_reviewer': False,
          'only_preparation_scope': True, 'gate_or_ci_authorization_not_in_this_claim': True, 'group_proved': False,
          'all_990_proved': False, 'registered_root_proved': False, 'publication_performed': False}
(HERE / 'source-review.json').write_bytes((json.dumps(report, indent=2, sort_keys=True) + '\n').encode())
paths = ['review_sources.py', 'source-review.json', 'original-baseline/reducer01-remote-readonly.json']
manifest = {'session_id': SESSION, 'status': report['status'],
            'files': [{'path': str((HERE / name).relative_to(REPO)), **fp((HERE / name).read_bytes())} for name in paths]}
(HERE / 'source-review-staging.json').write_bytes((json.dumps(manifest, indent=2, sort_keys=True) + '\n').encode())
print(json.dumps({'review': fp((HERE / 'source-review.json').read_bytes()),
                  'manifest': fp((HERE / 'source-review-staging.json').read_bytes()), 'source_count': len(reviewed)}))
