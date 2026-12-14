#!/usr/bin/env python3
"""Independently bind exact original row contracts and generated source bytes.

Session sess-20261214-0600-3beb. This is a source-construction audit, not a
Lean proof checker. Native strict compilation and complete kernel replay are
separate mandatory gates. Original Witeg/d425/324f/ced9 and f2f3 credit remains.
"""
from pathlib import Path
import datetime
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[5]
PREFIX = Path('verification/erdos1052/session-3beb/rows755-756-757')
PINNED = {
    755: (4337, 52, '6a2ced7a3299c272e741c930dd20225b7e40aecb', '5f525b74ba3ea4de26ab72e805930248128fa7caa68d991e11fc181ba7e319a4'),
    756: (14537, 433, 'af129ab18fdac76dc3642bea9b77075d54d61a2a', '7e6f7865e4c4070cc92927acbcaa2d325c10c52ffd7965b7c350609d1ffb21fd'),
    757: (8609, 200, 'b219f3049d0271ce36cee84df9f6b7532f1075f1', '0b3616cafce0693a1b741d24965ad009bb6637619da9b719ad77be4c21f061c6'),
}
FOUNDATION = {
    'lemmas/E1052H3Ced9/remaining/PureNumericDefault.lean': 'a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c',
    'lemmas/H3ResidualF2f3/Composition.lean': 'ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b',
    'lemmas/H3SegmentedF2f3/Adapter.lean': '3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f',
}
FORBIDDEN = ('sorry', 'admit', 'axiom', 'native_decide', 'unsafe', 'run_tac', 'elab', 'macro')

def sha(data):
    return hashlib.sha256(data).hexdigest()

def binding(path):
    data = path.read_bytes()
    return {'path': str(path.relative_to(ROOT)), 'bytes': len(data), 'sha256': sha(data)}

def git_blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def normalize(text):
    return re.sub(r'\s+', '', text)

def signature(text, name):
    matches = re.findall(r'\btheorem\s+' + re.escape(name) + r'\s*:\s*(.*?)\s*:=', text, re.S)
    assert len(matches) == 1, (name, len(matches))
    return matches[0]

def write_exclusive(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('x') as stream:
        stream.write(text)

def uncomment(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        pair = text[i:i+2]
        if pair == '/-':
            depth += 1
            i += 2
        elif depth and pair == '-/':
            depth -= 1
            i += 2
        elif depth:
            if text[i] == '\n':
                out.append('\n')
            i += 1
        elif pair == '--':
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    assert depth == 0
    return ''.join(out)

def main():
    selection_path = ROOT / PREFIX / 'row-selection.json'
    selection = json.loads(selection_path.read_text())
    assert selection['source_commit'] == '61fa3e91347285df3e135ed9ecc204f34b9a0f56'
    assert {r['index'] for r in selection['rows']} == set(PINNED)
    dependencies = []
    for name, digest in FOUNDATION.items():
        item = binding(ROOT / name)
        assert item['sha256'] == digest, name
        dependencies.append(item)
    rows = []
    for packet, (base, table_index, blob, digest) in PINNED.items():
        selected = next(r for r in selection['rows'] if r['index'] == packet)
        original_path = ROOT / PREFIX / 'originals' / f'CellOrdinary{base}.lean'
        original = original_path.read_text()
        assert sha(original_path.read_bytes()) == digest
        assert git_blob(original_path.read_bytes()) == blob
        original_namespace = re.search(r'^namespace (\S+)$', original, re.M).group(1)
        assert original_namespace == f'E1052H3Ced9.Remaining.Ordinary{base}'
        certificate = re.search(r'theorem accepted : test \.ordinary \d+ (0x[0-9a-f]+) = true', original).group(1)
        assert selected['row']['certificate'] == certificate
        assert selected['row']['base'] == base and selected['row']['original_index'] == table_index
        assert selected['row']['mode'] == 'ordinary'
        evidence = ROOT / PREFIX / f'row{packet}'
        manifest_path = evidence / 'generated-manifest.json'
        manifest = json.loads(manifest_path.read_text())
        assert manifest['packet']['index'] == packet
        assert manifest['packet']['row'] == selected['row']
        assert manifest['chunk_actions'] == 32
        count = manifest['segment_count']
        assert isinstance(count, int) and 0 < count <= 256
        directory = ROOT / f'lemmas/E1052Session3beb/Row{packet}'
        names = {'Data.lean', 'Initial.lean', 'Assembly.lean'} | {f'Segment{i:03}.lean' for i in range(count)}
        assert {p.name for p in directory.glob('*.lean')} == names
        recorded = {item['path']: item for item in manifest['files']}
        generated = []
        forbidden = dict.fromkeys(FORBIDDEN, 0)
        for path in sorted(directory.glob('*.lean')) + [evidence / 'Contracts.lean']:
            item = binding(path)
            assert item['path'] in recorded, item['path']
            assert all(recorded[item['path']][key] == item[key] for key in ('bytes', 'sha256'))
            item['matches_generator_manifest'] = True
            generated.append(item)
            code = uncomment(path.read_text())
            for lexeme in forbidden:
                forbidden[lexeme] += len(re.findall(r'\b' + lexeme + r'\b', code))
        assert not any(forbidden.values()), forbidden
        data = (directory / 'Data.lean').read_text()
        assembly = (directory / 'Assembly.lean').read_text()
        assert re.search(r'def cell : Nat := (\S+)', data).group(1) == certificate
        cursors = re.findall(r'^def cursor(\d{3}) : Cursor := (.+)$', data, re.M)
        assert [int(i) for i, _ in cursors] == list(range(count + 1))
        assert cursors[0][1].startswith('([(55, some ⟨2048, [31, 223, 607], ⟨1, 1⟩⟩)], ')
        assert cursors[-1][1] == '([], 0)'
        matches = {}
        for name in ('position', 'accepted', 'closed'):
            expected = signature(original, name)
            actual = re.sub(r'\bcell\b', certificate, signature(assembly, name))
            matches[name] = normalize(expected) == normalize(actual)
        assert all(matches.values()), matches
        assert assembly.count('  · decide +kernel\n') == 4
        assert f'namespace {original_namespace}\n' in assembly
        assert f'(show denote cursor{count:03d} = some 0 from rfl)' in assembly
        for i in range(count):
            assert f'import lemmas.E1052Session3beb.Row{packet}.Segment{i:03d}\n' in assembly
            assert f'residual{i:03d}.trans (' in assembly
        guard = f'''import lemmas.E1052Session3beb.Row{packet}.Assembly

/- Independent exact literal contracts, derived from the frozen original source.
Session sess-20261214-0600-3beb. Original names, table indices and values retained. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

example : _root_.WitegRejectedCover.ordinaryRows[{table_index}]? = some {base} ∧
    _root_.WitegNumericInstructions.ordinaryCells[{table_index}]? = some {certificate} :=
  @_root_.{original_namespace}.position

example : _root_.WitegNumericInstructions.test _root_.WitegForest.Mode.ordinary
    {base} {certificate} = true :=
  @_root_.{original_namespace}.accepted

example : (_root_.WitegForest.searchMode {base} 53
    _root_.WitegForest.Mode.ordinary).unresolved = 0 :=
  @_root_.{original_namespace}.closed

set_option pp.all true
#check @_root_.{original_namespace}.position
#check @_root_.{original_namespace}.accepted
#check @_root_.{original_namespace}.closed
#print axioms _root_.{original_namespace}.position
#print axioms _root_.{original_namespace}.accepted
#print axioms _root_.{original_namespace}.closed
'''
        guard_path = ROOT / PREFIX / 'foundation' / f'Row{packet}ExplicitContracts3beb.lean'
        write_exclusive(guard_path, guard)
        rows.append({'packet': packet, 'base': base, 'mode': 'ordinary', 'original_index': table_index,
                     'original_source': {'path': f'lemmas/E1052H3Ced9/remaining/CellOrdinary{base}.lean',
                                         'commit': selection['source_commit'], 'blob_sha1': blob,
                                         'sha256': digest, 'matches_selection_sha256': True},
                     'exact_textual_signature_match': matches,
                     'generator_manifest_sha256': sha(manifest_path.read_bytes()),
                     'source_file_count': len(generated), 'segments': count, 'cursor_count': len(cursors),
                     'initial_state_matches_original_literal': True, 'final_cursor_empty_and_zero': True,
                     'forbidden_lexemes': forbidden, 'generated_files': generated,
                     'explicit_guard': binding(guard_path)})
    result = {'session_id': 'sess-20261214-0600-3beb', 'reviewer': '/root/audit_prs',
              'reviewed_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
              'status': 'CONSTRUCTION_REVIEW_PASSED; FINAL_LEAN_GATES_PENDING',
              'historical_selection_commit': selection['source_commit'],
              'source_ref_claim_commit': 'a2965fcf1fac8a271500fde3549b81d2886e158c',
              'row_selection_sha256': sha(selection_path.read_bytes()),
              'audit_script': binding(Path(__file__).resolve()),
              'foundation_sources': dependencies, 'rows': rows,
              'allowed_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
              'soundness_checks': [
                  'Exact original position, acceptance and unconditional semantic signatures are retained.',
                  'All pending depths, states, raw fractions, duplicate tags and unused instruction code remain literal.',
                  'Only the full terminal cursor ([],0) is accepted; exhausted fuel is not a success condition.',
                  'Every segment is a kernel decision of the unchanged cached adapter; residual composition retains all work.',
                  'All four original test_of_residual guards are proved separately.',
                  'Independent root-qualified literal contracts disable automatic implicit hypotheses.',
                  'Untrusted generator, Python renderer and this audit are outside the theorem trust base.'
              ],
              'pending_gates': ['Strict native Lean 4.33.1 compilation of all exact frozen modules.',
                                'Fresh original numeric/Init closure replay and every importing project-module replay.',
                                'Explicit literal contracts, named standard-only axiom reports, all source/object/SDK identity checks.'],
              'rerun_review_on_source_hash_change': True,
              'whole_H3_proved': False, 'root_proved': False, 'stock_verdict': None}
    target = ROOT / PREFIX / 'foundation/construction-audit.json'
    write_exclusive(target, json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'audit': binding(target), 'rows': [
        {'packet': r['packet'], 'segments': r['segments'], 'guard': r['explicit_guard']}
        for r in rows]}, indent=2))

if __name__ == '__main__':
    main()
