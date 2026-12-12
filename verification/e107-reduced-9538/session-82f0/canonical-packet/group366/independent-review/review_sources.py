"""Independent Group366 source review; sess-20261211-2255-82f0.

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
SOURCE = 'lemmas/E107Session82f0/PacketGroups/Group366'
CLAIM = '00448a67ef4c0960d568ab703ffb7bebb1392232'
SESSION = 'sess-20261211-2255-82f0'
CANONICAL = 'OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H2_R2'
INTERMEDIATE = CANONICAL + '_H2_R1'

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

repair_bytes = (SCOPE / 'source-repair/repair.json').read_bytes()
assert fp(repair_bytes)['sha256'] == '97d6a7ed4b6a3bcda30763324534d49f9e231317754dc466d993bc37fc8e7faf'
repair = json.loads(repair_bytes)
assert repair['claim_commit'] == CLAIM and repair['session_id'] == SESSION
assert repair['original_source_commit'] == 'b6e1c930043bbd5dbd883a7db46735e5ce6b2135'
manifest_bytes = (REPO / repair['source_manifest']['path']).read_bytes()
assert fp(manifest_bytes) == identity(repair['source_manifest'])
assert fp(manifest_bytes)['sha256'] == 'd7aa54f2ded720e4b9a18b2f5042006c090507c97bbfa52a674ae83ff45aa1b6'
rows = {row['id']: row for row in json.loads(manifest_bytes)['files']}
observations_bytes = (HERE / 'original-baseline/remote-originals.json').read_bytes()
observations = json.loads(observations_bytes)
originals = {row['id']: base64.b64decode(row['content']) for row in observations['files']}
assert set(originals) == {'leaf10', 'leaf11'}
readonly = []
for row in repair['read_only_prerequisites']:
    data = (REPO / row['path']).read_bytes()
    frozen = subprocess.run(['git', 'show', CLAIM + ':' + row['path']], cwd=REPO,
                            env={**os.environ, 'GIT_NO_LAZY_FETCH': '1'}, capture_output=True, check=True).stdout
    assert data == frozen and fp(data) == identity(row)
    readonly.append({'path': row['path'], **fp(data), 'native_claim_bytes_equal': True})
assert len(readonly) == 4

reviewed, fixed, patches = [], {}, []
for number in (10, 11):
    key = 'leaf' + str(number)
    original = originals[key]
    assert fp(original) == rows[key]['original']
    path = SOURCE + '/Leaf' + str(number) + '.lean'
    data = (REPO / path).read_bytes()
    insertion = original.index(b'/-') + 2
    assert insertion == 96
    assert data == original[:insertion] + b'!' + original[insertion:]
    assert data[:insertion] + data[insertion + 1:] == original
    assert ('theorem OMA.solution : ' + INTERMEDIATE + '.H' + str(number - 9) + ' := by').encode() in data
    assert b'No external computation is an axiom.' in data[:end_comment(data, data.index(b'/-!'))]
    fixed[number] = (path, data)
    reviewed.append({'path': path, **fp(data), 'role': 'unchanged-original-with-one-module-doc-marker',
                     'original': fp(original), 'insertion_offset': insertion, 'inverse_exact': True})
    patches.append(''.join(difflib.unified_diff(original.decode().splitlines(True), data.decode().splitlines(True),
                                               fromfile=rows[key]['source_path'], tofile=path, n=0)))
fixed[12] = ('lemmas/E107Session82f0/PacketSmoke/Case373/Leaf.lean',
             (REPO / 'lemmas/E107Session82f0/PacketSmoke/Case373/Leaf.lean').read_bytes())

for number in (10, 11, 12):
    path = SOURCE + '/Validation/Leaf' + str(number) + '.lean'
    source_path, data = fixed[number]
    wrapped = (REPO / path).read_bytes()
    namespace = 'E107Group366Leaf' + str(number) + '_82f0'
    cut = end_comment(data, data.index(b'/-!'))
    prefix, suffix = ('\nnamespace ' + namespace + '\n').encode(), ('\nend ' + namespace + '\n').encode()
    assert cut == 744 and len(prefix) + len(suffix) == 64
    assert wrapped == data[:cut] + prefix + data[cut:] + suffix
    assert wrapped[:cut] + wrapped[cut + len(prefix):-len(suffix)] == data
    original_code = code_only(data)
    assert not re.search(rb'^\s*(namespace|end|section|open|export|variable)\b', original_code, re.M)
    assert re.findall(rb'^import (.+)$', original_code, re.M) == [rows['leaf' + str(number)]['imports'][0].encode()]
    reviewed.append({'path': path, **fp(wrapped), 'role': 'validation-only-namespace-delimiters',
                     'source_path': source_path, 'source': fp(data), 'namespace': namespace,
                     'inserted_bytes': 64, 'insertion_offset': cut, 'inverse_exact': True,
                     'literal_target': INTERMEDIATE + '.H' + str(number - 9),
                     'new_theorem_name': namespace + '.OMA.solution'})
    patches.append(''.join(difflib.unified_diff(data.decode().splitlines(True), wrapped.decode().splitlines(True),
                                               fromfile=source_path, tofile=path, n=0)))

# Review the actual original reducer statement and each exact range, independently
# of the new repair report's target/argument descriptions.
intermediate = (REPO / 'lemmas/E107Session82f0/PacketSmoke/Case373/Intermediate.lean').read_bytes()
quadrant = (REPO / 'lemmas/E107Session82f0/PacketSmoke/Case373/Quadrant.lean').read_bytes()
intervals = [(366, 371), (371, 373), (373, 376)]
for number, (lower, upper) in enumerate(intervals, 1):
    literal = f'def H{number} : Prop := ∀ i : Nat, {lower} ≤ i → i < {upper} → RawRefuted i'
    assert literal.encode() in intermediate
reducer_signature = 'theorem main : H1 → H2 → H3 → ' + CANONICAL + '.H2 := by'
assert reducer_signature.encode() in intermediate
assert 'def H2 : Prop := ∀ i : Nat, 366 ≤ i → i < 376 → RawRefuted i'.encode() in quadrant
closure_path = SOURCE + '/Validation/CloseGroup.lean'
closure = (REPO / closure_path).read_bytes()
expected_code = '\n'.join('import E107Group366ValidationLeaf' + str(number) + '_82f0' for number in (10, 11, 12))
expected_code += '\nnamespace E107Group366_82f0\ntheorem closed : ' + CANONICAL + '.H2 :=\n  ' + INTERMEDIATE + '.main\n'
expected_code += '\n'.join('    E107Group366Leaf' + str(number) + '_82f0.OMA.solution' for number in (10, 11, 12))
expected_code += '\nend E107Group366_82f0\n'
assert re.sub(rb'\s+', b' ', code_only(closure)).strip() == re.sub(rb'\s+', b' ', expected_code.encode()).strip()
reviewed.append({'path': closure_path, **fp(closure), 'role': 'exact-three-premise-reducer-application',
                 'theorem': 'E107Group366_82f0.closed', 'literal_target': CANONICAL + '.H2',
                 'new_hypotheses': 0, 'range': [366, 376], 'original_reducer_signature': reducer_signature,
                 'separate_leaf_ranges': intervals})
patches.append(''.join(difflib.unified_diff([], closure.decode().splitlines(True), fromfile='/dev/null', tofile=closure_path, n=0)))
assert ''.join(patches).encode() == (SCOPE / 'source-repair/source.patch').read_bytes()
assert {str(path.relative_to(REPO)) for path in (REPO / SOURCE).rglob('*.lean')} == {row['path'] for row in reviewed}
for row in reviewed:
    raw = (REPO / row['path']).read_bytes()
    corresponding = next(item for item in repair['written_sources'] if item['path'] == row['path'])
    assert fp(raw) == identity(corresponding)
    assert len(raw) <= 524288
    code = code_only(raw)
    assert b'"' not in code and not re.search(rb'\b(?:sorry|admit|axiom|native_decide|unsafe)\b', code)

report = {'schema': 'e107-group366-independent-source-review-v1', 'session_id': SESSION,
          'observed_utc': datetime.now(timezone.utc).isoformat(), 'claim_commit': CLAIM,
          'status': 'SOURCE_ONLY_REVIEW_PASS_PENDING_HOSTED_GATES',
          'repair_record': fp(repair_bytes), 'exact_root_source_patch': fp((SCOPE / 'source-repair/source.patch').read_bytes()),
          'independent_original_observations': fp(observations_bytes), 'source_manifest': fp(manifest_bytes),
          'six_new_sources': reviewed, 'readonly_native_claim_bindings': readonly,
          'module_doc_insertions_only_for_original_leaves': True,
          'wrapper_inverse_preserves_every_original_proof_data_credit_byte': True,
          'closed_group_has_no_new_premise': True, 'closed_group_scope': 'Only original quadrant.H2, cases366 through375.',
          'raw_credit_comment_axiom_word_preserved': True, 'six_files_within_524288_bytes': True,
          'new_lean_execution': False, 'source_or_gate_modified_by_reviewer': False,
          'Case373_pass_required_before_activation': True, 'group_proved': False,
          'all_990_proved': False, 'registered_root_proved': False, 'publication_performed': False}
(HERE / 'source-review.json').write_bytes((json.dumps(report, indent=2, sort_keys=True) + '\n').encode())
paths = ['review_sources.py', 'source-review.json']
manifest = {'session_id': SESSION, 'status': report['status'],
            'files': [{'path': str((HERE / name).relative_to(REPO)), **fp((HERE / name).read_bytes())} for name in paths]}
(HERE / 'source-review-staging.json').write_bytes((json.dumps(manifest, indent=2, sort_keys=True) + '\n').encode())
print(json.dumps({'review': fp((HERE / 'source-review.json').read_bytes()),
                  'manifest': fp((HERE / 'source-review-staging.json').read_bytes()), 'source_count': len(reviewed)}))
