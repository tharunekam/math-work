#!/usr/bin/env python3
"""Prepare an inert row759 packet from immutable accepted row700 controls."""
from pathlib import Path
import ast
import hashlib
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
REPO = Path('/workspace/scratch/448e01ac7b0a/e1052-worktree')
BASE = '4d3d89e5deb903b172d6a0c781a8eaaa8c3b8de8'
OLD = 'verification/erdos1052/session-026b/row700/'
NEW = 'verification/erdos1052/session-026b/row759/'
CLAIM = '5a5a94d0e9a245b8a05fa69ace49060832fb2821'
ORIGINAL = '61fa3e91347285df3e135ed9ecc204f34b9a0f56'
CONTRACT = ROOT.parent / 'review-759/ExpectedTypes759.lean'
FILES, CHANGES = [], []


def bind(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}


def get_old(path):
    return subprocess.check_output(['git', 'show', BASE + ':' + OLD + path], cwd=REPO)


def write(path, raw):
    raw = raw.encode() if isinstance(raw, str) else raw
    target = ROOT / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(raw)
    if path not in FILES:
        FILES.append(path)
    return bind(raw)


def replace(text, old, new, required=True):
    count = text.count(old)
    if required:
        assert count, repr(old)
    if count:
        CHANGES.append({'old': old[:100], 'new': new[:100], 'occurrences': count})
    return text.replace(old, new)


def assignment(text, name, expression):
    nodes = [n for n in ast.parse(text).body if isinstance(n, ast.Assign)
             and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name)
             and n.targets[0].id == name]
    assert len(nodes) == 1, name
    node = nodes[0]
    lines = text.splitlines(keepends=True)
    lines[node.lineno-1:node.end_lineno] = [name + ' = ' + expression + '\n']
    return ''.join(lines)


def value(text, name):
    node = next(n for n in ast.parse(text).body if isinstance(n, ast.Assign)
                and isinstance(n.targets[0], ast.Name) and n.targets[0].id == name)
    return ast.literal_eval(node.value)


def function(text, name, source):
    old = [n for n in ast.parse(text).body if isinstance(n, ast.FunctionDef) and n.name == name]
    new = [n for n in ast.parse(source).body if isinstance(n, ast.FunctionDef) and n.name == name]
    assert len(old) == len(new) == 1, name
    lines = text.splitlines(keepends=True)
    lines[old[0].lineno-1:old[0].end_lineno] = [ast.get_source_segment(source, new[0]) + '\n']
    return ''.join(lines)


def row_names(text):
    # Labels only: never substitute arbitrary numerals or alter certificate/hash bytes.
    for old, new in [('ExpectedTypes700', 'ExpectedTypes759'), ('Row700', 'Row759'),
                     ('row700', 'row759'), ('ROW700', 'ROW759'), ('row 700', 'row 759'),
                     ('Ordinary22133', 'Ordinary8521'), ('ordinary22133', 'ordinary8521'),
                     ('packed700', 'packed759'), ('packet700', 'packet759')]:
        text = replace(text, old, new, False)
    return text


original_path = 'lemmas/E1052H3Ced9/remaining/CellOrdinary8521.lean'
original = subprocess.check_output(['git', 'show', ORIGINAL + ':' + original_path], cwd=REPO)
original_binding = bind(original)
assert original_binding == {'bytes': 1359,
    'sha256': '0e9562e656f7af0d2fd198bcec68c9d7b64e85f9d7535cd7d67db22298da3545',
    'git_blob': '8a17eba428faaa65d9989ca22674f75f9582c64e'}
words = re.findall(rb'0x[0-9a-f]+', original)
assert len(words) == 2 and words[0] == words[1]
C = words[0].decode()
old_word = re.search(r'0x[0-9a-f]+', get_old('generation/GenerateRow700.lean').decode())[0]
n = int(C, 16) >> 7
digits = []
while n:
    if n & 1:
        digits.append(8)
        n >>= 1
    else:
        digits.append(1 if n & 2 else 0)
        n >>= 2
counts = {str(k): digits.count(k) for k in (0, 1, 8)}
cutoff = 2 ** (int(C, 16) % 128)
assert (len(digits), counts, cutoff) == (1070, {'0': 78, '1': 392, '8': 600}, 9007199254740992)

preserved = ['inputs/PureNumericDefault.lean', 'inputs/Composition.lean', 'inputs/Adapter.lean',
             'harness/verify.py', 'harness/setup_runtime.py', 'harness/accepted-runtime-manifest.json',
             'authentication/lean-module.cpp']
for path in preserved:
    write(path, get_old(path))
write('inputs/CellOrdinary8521.lean', original)
contract = CONTRACT.read_bytes()
contract_binding = bind(contract)
assert contract_binding == {'bytes': 2067,
    'sha256': '3a02b155d3a4a267a864871ddff8d3e31719693106e015d6bb3b0f945cf5a424',
    'git_blob': '64f3cc1842f9b7ae66e5038f7e9b777afa429976'}
write('review/ExpectedTypes759.lean', contract)

# The accepted df99 row718 producer continues through zero-code pending work.
# This is an untrusted data producer; no source or acceptance theorem is changed.
generator = (ROOT / 'preparation/peer718-GenerateRow718.lean').read_text()
peer_word = re.search(r'0x[0-9a-f]+', generator)[0]
for old, new in [('row 718', 'row 759'), ('row718', 'row759'), ('packed718', 'packed759'),
                 ('sess-20261214-0410-df99', 'sess-20261214-0607-026b'),
                 ('a2ea2ceeb20e9fa723ff287722237e1afbc03626', CLAIM),
                 ('CellOrdinary19961', 'CellOrdinary8521'), (peer_word, C),
                 ('\\"row\\":718', '\\"row\\":759'), ('\\"w\\":19961', '\\"w\\":8521'),
                 ('\\"position\\":645', '\\"position\\":197'),
                 ('36028797018963968', '9007199254740992'),
                 ('actionCount != 830', 'actionCount != 1070'),
                 ('filter 19961 53 .ordinary', 'filter 8521 53 .ordinary')]:
    generator = replace(generator, old, new)
generator = replace(generator, 'by sess-20261214-0603-7a76. Generated values are not proof evidence.',
                    'by sess-20261214-0603-7a76. The bounded dynamic loop follows released\n'
                    'row718 by sess-20261214-0410-df99. Generated values are not proof evidence.')
generator_binding = write('generation/GenerateRow759.lean', generator)

emitter = row_names(get_old('generation/generate_modules.py').decode())
emitter = replace(emitter, old_word, C)
for old, new in [('position741', 'position197'),
                 ('(700, 22133, 53, "ordinary", 741)', '(759, 8521, 53, "ordinary", 197)'),
                 ('18014398509481984', '9007199254740992'),
                 ('data["actions"] == 809', 'data["encoded_actions"] == 1070'),
                 ('assert data["chunk_fuel"] == 32',
                  'assert data["schema_version"] == 1\n    assert data["chunk_fuel"] == 32 and data["max_segments"] == 64\n'
                  '    assert data["fully_terminated"] is True\n    segments = data["segments"]\n'
                  '    assert type(segments) is int and 34 <= segments <= 64'),
                 ('len(cursors) == 27', 'len(cursors) == segments + 1'),
                 ('32 * i, 809', '32 * i, 1070'), ('i == 26', 'i == segments'),
                 ('range(26)', 'range(segments)'),
                 ('makeConfig 22133 53', 'makeConfig 8521 53'),
                 ('fastTable 22133 53', 'fastTable 8521 53'),
                 ('filter 22133 53', 'filter 8521 53'),
                 ('ordinaryRows[741]? = some 22133', 'ordinaryRows[197]? = some 8521'),
                 ('ordinaryCells[741]?', 'ordinaryCells[197]?'),
                 ('test .ordinary 22133', 'test .ordinary 8521'),
                 ('test_of_residual .ordinary 22133', 'test_of_residual .ordinary 8521'),
                 ('searchMode 22133 53', 'searchMode 8521 53'),
                 ('"original_manifest_index": 700', '"original_manifest_index": 759'),
                 ('"original_position": 741', '"original_position": 197'),
                 ('"segments": 26', '"segments": segments'),
                 ('OUT.mkdir(parents=True, exist_ok=True)',
                  'assert not OUT.exists(), "Refusing to replace generated source directory"\n    OUT.mkdir(parents=True)')]:
    emitter = replace(emitter, old, new)
emitter_binding = write('generation/generate_modules.py', emitter)

old_builder = get_old('harness/build_manifest.py').decode()
deps = value(old_builder, 'MODULES')[:3]
base_targets = value(old_builder, 'AXIOM_TARGETS')[:14]
fixed = {k: v for k, v in value(old_builder, 'FIXED').items()
         if k not in {'ExpectedTypes700.lean', 'original/CellOrdinary22133.lean'}}
fixed['ExpectedTypes759.lean'] = contract_binding
fixed['original/CellOrdinary8521.lean'] = original_binding

generate = row_names(get_old('harness/generate.py').decode())
generate = assignment(generate, 'CLAIM', repr(CLAIM))
generate = assignment(generate, 'PACKED', 'int(' + repr(C[2:]) + ', 16)')
pinned = []
for src, dst, size, sha, blob in value(get_old('harness/generate.py').decode(), 'PINNED'):
    src, dst = row_names(src), row_names(dst)
    if 'CellOrdinary8521' in src: b = original_binding
    elif 'ExpectedTypes759' in src: b = contract_binding
    elif 'GenerateRow759' in src: b = generator_binding
    elif src.endswith('generate_modules.py'): b = emitter_binding
    else: b = {'bytes': size, 'sha256': sha, 'git_blob': blob}
    pinned.append((src, dst, b['bytes'], b['sha256'], b['git_blob']))
generate = assignment(generate, 'PINNED', repr(pinned))
generate = assignment(generate, 'GENERATED', 'None  # Actual segment count is bound after cursor validation.')
for old, new in [('{"session_id", "row", "w", "e", "mode", "position", "packed",\n                      "cutoff", "actions", "chunk_fuel", "cursors"}',
                  '{"schema_version", "session_id", "row", "w", "e", "mode", "position", "packed",\n'
                  '                      "cutoff", "encoded_actions", "chunk_fuel", "max_segments",\n'
                  '                      "segments", "fully_terminated", "cursors"}'),
                 ('(700, 22133, 53, "ordinary", 741)', '(759, 8521, 53, "ordinary", 197)'),
                 ('18014398509481984', '9007199254740992'),
                 ('data["actions"] == 809', 'data["encoded_actions"] == 1070'),
                 ('Counter({0: 68, 1: 223, 8: 518})', 'Counter({0: 78, 1: 392, 8: 600})'),
                 ('cursors = data["cursors"]\n    need(type(cursors) is list and len(cursors) == 27, "expected27 complete cursors")',
                  'need(data["schema_version"] == 1 and data["max_segments"] == 64 and\n'
                  '         data["fully_terminated"] is True, "bounded completed full-cursor trace required")\n'
                  '    segments = data["segments"]\n'
                  '    need(type(segments) is int and 34 <= segments <= 64, "invalid observed segment count")\n'
                  '    cursors = data["cursors"]\n'
                  '    need(type(cursors) is list and len(cursors) == segments + 1, "complete cursor count differs")'),
                 ('32 * index, 809', '32 * index, 1070'), ('index == 26', 'index == segments'),
                 ('data = cursor_data((generation / "row759-cursors.json").read_bytes())',
                  'data = cursor_data((generation / "row759-cursors.json").read_bytes())\n'
                  '        segments = data["segments"]\n'
                  '        generated = [PREFIX + ".Cursors"] + [PREFIX + ".Segment%02d" % i\n'
                  '            for i in range(segments)] + [PREFIX + ".Final"]'),
                 ('== 700', '== 759'), ('== 741', '== 197'), ('== 809', '== 1070'),
                 ('{"0": 68, "1": 223, "8": 518}', '{"0": 78, "1": 392, "8": 600}'),
                 ('["segments"] == 26', '["segments"] == segments'),
                 ('for name in GENERATED', 'for name in generated'),
                 ('zip(GENERATED, generated_manifest["files"])', 'zip(generated, generated_manifest["files"])'),
                 ('expected exact ordered28 generated module files', 'expected exact observed ordered generated module files'),
                 ('len(actual_all) == 33', 'len(actual_all) == segments + 7'),
                 ('exact33-source snapshot differs', 'exact observed source snapshot differs'),
                 ('"status": "FAILED_GENERATION", "row": 700', '"status": "FAILED_GENERATION", "row": 759'),
                 ('"row": 700, "position": 741, "base": 22133', '"row": 759, "position": 197, "base": 8521'),
                 ('"instructions": 809', '"instructions": 1070'),
                 ('"segments": 26', '"segments": segments'),
                 ('"cursors": 27, "generated_modules": 28, "staged_lean_files": 33',
                  '"cursors": segments + 1, "generated_modules": segments + 2, "staged_lean_files": segments + 7')]:
    generate = replace(generate, old, new)
generate_binding = write('harness/generate.py', generate)

# Binding the trace to the same immutable candidate commit fixes N before proof
# checking. Import only our reviewed/pinned local generator control, never data.
builder = row_names(old_builder)
builder = assignment(builder, 'CLAIM', repr(CLAIM))
builder = assignment(builder, 'FIXED', repr(fixed))
builder = assignment(builder, 'MODULES', repr(deps))
builder = assignment(builder, 'AXIOM_TARGETS', repr(base_targets))
builder = replace(builder, '    entries = []\n', '''    generator_file = Path(__file__).resolve().with_name("generate.py")
    need(binding(generator_file.read_bytes())["sha256"] == GENERATOR_CONTROL_SHA,
         "reviewed full-cursor control differs")
    generator_spec = importlib.util.spec_from_file_location("row759_cursor_control", generator_file)
    need(generator_spec is not None and generator_spec.loader is not None, "cannot load cursor validator")
    generator_control = importlib.util.module_from_spec(generator_spec)
    generator_spec.loader.exec_module(generator_control)
    cursor_path = root.parent / "generation/row759-cursors.json"
    cursor_raw = cursor_path.read_bytes()
    need(git_bytes(args.source_commit + ":" + PREFIX + "generation/row759-cursors.json") == cursor_raw,
         "full cursor trace differs from immutable candidate checkpoint")
    data = generator_control.cursor_data(cursor_raw)
    segments = data["segments"]
    modules = MODULES + ["lemmas.E1052Session026b.Row759.Cursors"] + [
        "lemmas.E1052Session026b.Row759.Segment%02d" % i for i in range(segments)] + [
        "lemmas.E1052Session026b.Row759.Final", "ExpectedTypes759"]
    targets = AXIOM_TARGETS + ["E1052Session026b.Row759.initial", "E1052Session026b.Row759.cutoff_exact"] + [
        "E1052Session026b.Row759.segment%02d" % i for i in range(segments)] + [
        "E1052Session026b.Row759." + name for name in ("residual_closed", "position", "accepted", "closed")] + [
        "ExpectedTypes759." + name for name in ("position_exact", "accepted_exact", "closed_exact")]
    emitted_path = root.parent / "generation/row759-generated-manifest.json"
    emitted_raw = emitted_path.read_bytes()
    need(git_bytes(args.source_commit + ":" + PREFIX + "generation/row759-generated-manifest.json") == emitted_raw,
         "generated source inventory differs from immutable candidate checkpoint")
    emitted = generator_control.unique_json(emitted_raw)
    need(emitted["session_id"] == SESSION and emitted["original_manifest_index"] == 759 and
         emitted["original_position"] == 197 and emitted["original_source_sha256"] ==
         FIXED["original/CellOrdinary8521.lean"]["sha256"] and emitted["exact_actions"] == 1070 and
         emitted["action_counts"] == {"0": 78, "1": 392, "8": 600} and
         emitted["segment_fuel"] == 32 and emitted["segments"] == segments and
         emitted["pending_counts"] == [len(c[0]) for c in data["cursors"]],
         "generated source inventory metadata differs from exact trace")
    expected_generated = ["source/" + m.replace(".", "/") + ".lean" for m in modules[3:-1]]
    need([row["path"] for row in emitted["files"]] == expected_generated,
         "generated source inventory is not the exact contiguous observed chain")
    for row in emitted["files"]:
        need(binding((root.parent / row["path"]).read_bytes())["sha256"] == row["sha256"],
             "generated source hash differs from the committed trace inventory")
    entries = []
''')
builder = replace(builder, 'VERIFY_SHA256 = ', 'GENERATOR_CONTROL_SHA = ' + repr(generate_binding['sha256']) + '\nVERIFY_SHA256 = ')
for old, new in [('for module in MODULES]', 'for module in modules]'),
                 ('Segment00..25', 'the exact observed contiguous segments'),
                 ('table index 741', 'table index 197'), ('base 22133', 'base 8521'),
                 ('"axiom_targets": AXIOM_TARGETS', '"axiom_targets": targets'),
                 ('"source_modules": 32, "candidate_modules": 28', '"source_modules": segments + 6, "candidate_modules": segments + 2'),
                 ('"segments": 26', '"segments": segments'), ('"encoded_actions": 809', '"encoded_actions": 1070'),
                 ('"cursors": 27', '"cursors": segments + 1'),
                 ('"named_axiom_reports": 49, "canonical_commands": 67',
                  '"named_axiom_reports": segments + 23, "canonical_commands": 2 * segments + 15'),
                 ('"table_index": 741, "base": 22133', '"table_index": 197, "base": 8521'),
                 ('"cutoff_exponent": 54', '"cutoff_exponent": 53'),
                 ('"cutoff": 18014398509481984', '"cutoff": 9007199254740992'),
                 ('{"0": 68, "1": 223, "8": 518}', '{"0": 78, "1": 392, "8": 600}'),
                 ('598a6642a34c8356675c0f2e43eb935e3435ee38', original_binding['git_blob']),
                 ('e15ea245d1c809dcfece2ba533b39155b2c92c5e', contract_binding['git_blob']),
                 ('len(manifest["sources"]) == 32 and len(AXIOM_TARGETS) == 49',
                  'len(manifest["sources"]) == segments + 6 and len(targets) == segments + 23'),
                 ('"modules": 32, "axiom_reports": 49, "canonical_commands": 67',
                  '"modules": segments + 6, "axiom_reports": segments + 23, "canonical_commands": 2 * segments + 15')]:
    builder = replace(builder, old, new)
builder_binding = write('harness/build_manifest.py', builder)

publisher = row_names(get_old('harness/publish_owned.py').decode())
publisher = assignment(publisher, 'CLAIM_COMMIT', repr(CLAIM))
publisher = replace(publisher, 'import argparse, hashlib, json, os, re, shutil, subprocess, tarfile',
                    'import argparse, hashlib, importlib.util, json, os, re, shutil, subprocess, tarfile')
for old, new in [('row[ _-]?700', 'row[ _-]?759'), ('packet[ _-]?700', 'packet[ _-]?759'),
                 ('(?:row|packet)[ _-]?700', '(?:row|packet)[ _-]?759'),
                 ('(?:OPEN|PROVED|RELEASED|DEAD_END|SUBMITTED|MERGED|READY_FOR_PUBLISH)',
                  '(?:OPEN|PROVED_RELEASED|PROVED|RELEASED|DEAD_END|SUBMITTED|MERGED|READY_FOR_PUBLISH)'),
                 ('(?<![0-9])22133', '(?<![0-9])8521')]:
    publisher = replace(publisher, old, new)
publisher = replace(publisher, '        expected = ["Cursors.lean"] + ["Segment%02d.lean" % i for i in range(26)] + ["Final.lean"]', '''        control_path = Path(__file__).resolve().with_name("generate.py")
        require(sha(control_path) == GENERATOR_CONTROL_SHA, "Reviewed generator control differs")
        spec = importlib.util.spec_from_file_location("row759_publication_cursor_control", control_path)
        require(spec is not None and spec.loader is not None, "Cannot load cursor validator")
        control = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(control)
        trace = control.cursor_data((work / "generation/row759-cursors.json").read_bytes())
        segments = trace["segments"]
        expected = ["Cursors.lean"] + ["Segment%02d.lean" % i for i in range(segments)] + ["Final.lean"]
        emitted = control.unique_json((work / "generation/row759-generated-manifest.json").read_bytes())
        require(emitted["session_id"] == SESSION and emitted["original_manifest_index"] == 759 and
                emitted["segments"] == segments and emitted["segment_fuel"] == 32 and
                emitted["pending_counts"] == [len(c[0]) for c in trace["cursors"]],
                "Generated manifest differs from the full observed cursor trace")
        require([r["path"] for r in emitted["files"]] == ["source/" + PROOF + "/" + n for n in expected],
                "Generated manifest does not list the exact contiguous observed chain")
        for row in emitted["files"]:
            require(sha(work / row["path"]) == row["sha256"], "Generated source digest differs")''')
publisher = replace(publisher, 'CLAIM_COMMIT = ', 'GENERATOR_CONTROL_SHA = ' + repr(generate_binding['sha256']) + '\nCLAIM_COMMIT = ')
publisher_binding = write('harness/publish_owned.py', publisher)
workflow = row_names(get_old('harness/prepared-workflow.yml').decode())
workflow_binding = write('harness/prepared-workflow.yml', workflow)

record = {
    'schema': 'e1052-row759-generation-inputs-v1', 'session_id': 'sess-20261214-0607-026b',
    'status': 'UNTRUSTED_GENERATION_INPUTS_ONLY', 'claim_commit': CLAIM,
    'claim_scope': 'h3_ordinary8521_row759_segmented_026b',
    'accepted_control_baseline_commit': BASE,
    'dynamic_loop_reference': {'commit': CLAIM,
        'path': 'verification/erdos1052/session-df99/row718/GenerateRow718.lean',
        **bind((ROOT / 'preparation/peer718-GenerateRow718.lean').read_bytes())},
    'original': {'commit': ORIGINAL, 'path': original_path, **original_binding,
        'namespace': 'E1052H3Ced9.Remaining.Ordinary8521'},
    'exact_row': {'packet_index': 759, 'mode': 'ordinary', 'base': 8521, 'exponent': 53,
        'table_index': 197, 'packed': C, 'cutoff_exponent': 53, 'cutoff': str(cutoff),
        'encoded_actions': 1070, 'action_counts': counts, 'segment_fuel': 32,
        'segments': None, 'min_segments': 34, 'max_segments': 64,
        'terminal_cursor': [[], 0], 'continue_after_zero_code': True},
    'generator': generator_binding, 'emitter': emitter_binding, 'independent_contract': contract_binding,
    'expected_gate_formulas': {'candidate_modules': 'N+2', 'source_modules': 'N+6',
        'staged_lean_files': 'N+7', 'native_objects': 'N+7', 'full_cursors': 'N+1',
        'literal_contracts': 3, 'named_axiom_reports': 'N+23', 'canonical_commands': '2*N+15',
        'N': 'Actual observed full-cursor segments, bound to immutable candidate commit before checking'},
    'historical_failure': {'commit': 'f374f461ee443b6ee677d267a999f79b74fd1ce1',
        'path': 'verification/erdos1052/session-9464/h3-grid-reconciliation/results/failure-records.json',
        'sha256': '90c6029b3269e9909afb7c4b11397dc7362a2808cada6737a4dc45af3572a1eb',
        'exit_code': 1, 'reason': 'Explicit Lean kernel excessive memory consumption',
        'elapsed_seconds': 91.009023, 'peak_rss_kib': 5121116,
        'memory_mib': 5000, 'timeout_seconds': 300, 'timed_out': False, 'memory_limit_hit': False},
    'boundary': 'No generation or Lean proof run has occurred. Complete ordered cursors and exact([],0) are required; code0 alone is not completion. Every observed transition must pass fresh native compilation and separate kernel replay.',
    'credit': 'Original Witeg/PureNumericDefault contributors, d425/324f/ced9/f2f3, 7a76 full-cursor segmentation, df99 row718 bounded dynamic producer, and accepted session026b row700 controls.'}
write('generation/input-binding.json', json.dumps(record, indent=2) + '\n')

readme = '''# Exact original E1052 row759 inert packet

Session sess-20261214-0607-026b owns scope
`h3_ordinary8521_row759_segmented_026b` under atomic claim
5a5a94d0e9a245b8a05fa69ace49060832fb2821. The unchanged original target is
ordinary8521, table index197, exponent53, original packet row759.

Status: locally prepared controls and independent literal contracts. No
generation, Lean compilation, kernel replay, hosted job, or remote write has
been performed by this preparation. Proof acceptance remains pending.

## Full cursor generation and frozen native gate

The original certificate contains1070 encoded actions. This does not determine
the full computation length: zero-code actions can still process pending work.
The accepted row718 producer pattern repeatedly applies the unchanged cached
adapter with fuel32 while work remains, bounded by64 segments, and requires the
exact final cursor `([],0)`. All states, pending depths, tag order, rational
numerators/denominators, and remaining code are retained. An unfinished cursor,
unconsumed code, failure, or exhausted bound fails closed.

The observed countN is validated in34..64. The emitter produces Cursors,
Segment00 through Segment(N-1), and Final. The controlled publisher commits the
exact trace, emitted inventory, and candidate sources. The source-manifest
builder binds that same trace and every source byte to the immutable candidate
commit before the native gate. It derives N+6 compiled modules, N+23 named
standard-only axiom reports,2N+15 real commands, and N+7 native objects. Three
independent literal contracts retain the exact original position, accepted,
and closed conclusions without added premises.

The canonical verifier, runtime installer, full3811-entry runtime manifest,
three original dependencies, and official serializer source are byte-identical
to accepted row700 controls at4d3d89e5deb903b172d6a0c781a8eaaa8c3b8de8.
Verifier SHA256:d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044.
Runtime manifest SHA256:58c5e235efa0908e5a04b8d14a8cbdfc308ad8fb8f4ef733ac08eee0b91be99a.
All strict trust0, warning-as-error, one-thread, M3500/300second compilation,
separate kernel replay, process/RSS, immutable-source, and standard-axiom gates
remain unchanged. Generation is untrusted and its objects never enter the
fresh canonical verification project.

## Activation and evidence

`harness/prepared-workflow.yml` is an inert template. The root coordinator may
activate independently reviewed exact bytes at
`.github/workflows/e1052-row759-026b.yml`. The controlled publisher checks the
latest exact claim, pulls with rebase before every push, never forces, and
writes only this packet and Row759 source paths. Raw failed prefixes and native
objects are preserved; terminal workflow success requires the real gate and
evidence publication to pass. The original monolithic kernel-memory failure
remains recorded in input-binding.json; it is not reinterpreted as a proof.

Preserve original Witeg/PureNumericDefault, d425,324f,ced9,f2f3,7a76 attribution,
df99's dynamic row718 producer pattern, and session026b's accepted row700
controls. The independent literal contract was transcribed by audit_prs.
No complete-H3, stock-checker, upstream publication, merge, or leaderboard
credit is claimed by this packet.
'''
write('README.md', readme)

syntax = []
for path in FILES:
    if path.endswith('.py'):
        ast.parse((ROOT / path).read_text(), filename=path)
        compile((ROOT / path).read_text(), path, 'exec', dont_inherit=True)
        syntax.append(path)
for path in preserved:
    assert (ROOT / path).read_bytes() == get_old(path), path
for path in FILES:
    if path.endswith(('.py', '.lean', '.yml')) and path not in preserved:
        raw = (ROOT / path).read_text()
        assert old_word not in raw, path
        assert not any(x in raw for x in ['Row700', 'ExpectedTypes700', 'row700', 'Ordinary22133']), path
        if path in {'inputs/CellOrdinary8521.lean', 'review/ExpectedTypes759.lean'}:
            assert re.findall(r'0x[0-9a-f]+', raw) == [C, C], path
summary = {'status': 'LOCAL_INERT_PACKET_SYNTAX_PASSED_NATIVE_PENDING',
           'session_id': 'sess-20261214-0607-026b', 'baseline': BASE, 'claim_commit': CLAIM,
           'row': 759, 'exact_row': record['exact_row'],
           'expected_gate_formulas': record['expected_gate_formulas'],
           'python_syntax_checked': syntax, 'lean_executed': False, 'remote_mutation': False,
           'preserved_paths_byte_identical': preserved,
           'files': [{'path': p, **bind((ROOT / p).read_bytes())} for p in sorted(FILES)]}
(ROOT / 'preparation/inventory.json').write_text(json.dumps(summary, indent=2) + '\n')
(ROOT / 'preparation/adaptation-log.json').write_text(json.dumps(CHANGES, indent=2) + '\n')
print(json.dumps({'status': summary['status'], 'files': len(FILES), 'encoded_actions': 1070,
                  'observed_segments': None, 'bounds': [34, 64], 'syntax_checks': len(syntax)}))
