#!/usr/bin/env python3
"""Adapt only row identity and observed-count binding in the accepted row700 v2 reader."""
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
CHANGES = []


def bind(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}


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


original = subprocess.check_output(['git', 'show', BASE + ':' + OLD + 'authentication/authenticate-v2.py'], cwd=REPO)
auth = original.decode()
for old, new in [('ExpectedTypes700', 'ExpectedTypes759'), ('Row700', 'Row759'),
                 ('row700', 'row759'), ('ROW700', 'ROW759'), ('row 700', 'row 759'),
                 ('Ordinary22133', 'Ordinary8521'), ('ordinary22133', 'ordinary8521'),
                 ('packed700', 'packed759'), ('packet700', 'packet759')]:
    auth = replace(auth, old, new, False)
builder = (ROOT / 'harness/build_manifest.py').read_text()
record = json.loads((ROOT / 'generation/input-binding.json').read_text())
for name, expression in [('CLAIM', repr(record['claim_commit'])),
                          ('PACKED_WORD', 'int(' + repr(record['exact_row']['packed']) + ', 16)'),
                          ('FIXED', repr(value(builder, 'FIXED'))),
                          ('MODULES', repr(value(builder, 'MODULES'))),
                          ('TARGETS', repr(value(builder, 'AXIOM_TARGETS'))),
                          ('GENERATED', '[]')]:
    auth = assignment(auth, name, expression)
for name, path in [('BUILDER', 'harness/build_manifest.py'), ('ORCHESTRATOR', 'harness/generate.py'),
                   ('WORKFLOW', 'harness/prepared-workflow.yml'), ('PUBLISHER', 'harness/publish_owned.py'),
                   ('GENERATOR_SHA256', 'generation/GenerateRow759.lean'), ('EMITTER_SHA256', 'generation/generate_modules.py')]:
    auth = assignment(auth, name, repr(bind((ROOT / path).read_bytes())['sha256']))
auth = replace(auth, 'GENERATED = []',
               'GENERATED = []\nDEPENDENCIES = MODULES.copy()\nBASE_TARGETS = TARGETS.copy()\nSEGMENTS = None')
for old, new in [('table index 741', 'table index 197'), ('base 22133', 'base 8521'),
                 ('"source_modules": 32', '"source_modules": SEGMENTS + 6'),
                 ('"candidate_modules": 28', '"candidate_modules": SEGMENTS + 2'),
                 ('"segments": 26', '"segments": SEGMENTS'),
                 ('"encoded_actions": 809', '"encoded_actions": 1070'),
                 ('"cursors": 27', '"cursors": SEGMENTS + 1'),
                 ('"named_axiom_reports": 49', '"named_axiom_reports": SEGMENTS + 23'),
                 ('"canonical_commands": 67', '"canonical_commands": 2 * SEGMENTS + 15'),
                 ('ordinaryRows[741]? = some 22133', 'ordinaryRows[197]? = some 8521'),
                 ('ordinaryCells[741]?', 'ordinaryCells[197]?'),
                 ('WitegForest.Mode.ordinary 22133', 'WitegForest.Mode.ordinary 8521'),
                 ('WitegForest.searchMode 22133 53', 'WitegForest.searchMode 8521 53'),
                 ('built["modules"] == 32', 'built["modules"] == SEGMENTS + 6'),
                 ('built["axiom_reports"] == 49', 'built["axiom_reports"] == SEGMENTS + 23'),
                 ('built["canonical_commands"] == 67', 'built["canonical_commands"] == 2 * SEGMENTS + 15'),
                 ('{"session_id", "row", "w", "e", "mode", "position", "packed",\n                      "cutoff", "actions", "chunk_fuel", "cursors"}',
                  '{"schema_version", "session_id", "row", "w", "e", "mode", "position", "packed",\n'
                  '                      "cutoff", "encoded_actions", "chunk_fuel", "max_segments",\n'
                  '                      "segments", "fully_terminated", "cursors"}'),
                 ('(700, 22133, 53, "ordinary", 741)', '(759, 8521, 53, "ordinary", 197)'),
                 ('2 ** 54', '2 ** 53'), ('PACKED_WORD % 128 == 54', 'PACKED_WORD % 128 == 53'),
                 ('data["actions"]', 'data["encoded_actions"]'), ('== 809', '== 1070'),
                 ('{"0": 68, "1": 223, "8": 518}', '{"0": 78, "1": 392, "8": 600}'),
                 ('cursors = data["cursors"]\n    need(type(cursors) is list and len(cursors) == 27, "wrong complete cursor count")',
                  'need(data["schema_version"] == 1 and data["max_segments"] == 64 and\n'
                  '         data["fully_terminated"] is True, "bounded completed full-cursor trace required")\n'
                  '    segments = data["segments"]\n'
                  '    need(type(segments) is int and 34 <= segments <= 64, "invalid observed segment count")\n'
                  '    cursors = data["cursors"]\n'
                  '    need(type(cursors) is list and len(cursors) == segments + 1, "wrong complete cursor count")'),
                 ('32 * index, 809', '32 * index, 1070'), ('index == 26', 'index == segments'),
                 ('== 700', '== 759'), ('== 741', '== 197'),
                 ('["segments"] == 26', '["segments"] == SEGMENTS'),
                 ('"row": 700, "position": 741, "base": 22133', '"row": 759, "position": 197, "base": 8521'),
                 ('"instructions": 809', '"instructions": 1070'),
                 ('"generated_modules": 28', '"generated_modules": SEGMENTS + 2'),
                 ('"staged_lean_files": 33', '"staged_lean_files": SEGMENTS + 7'),
                 ('len(expected) == 67', 'len(expected) == 2 * SEGMENTS + 15'),
                 ('len(commands) == 67 and len(headers) == 33 and len(reports) == 49',
                  'len(commands) == 2 * SEGMENTS + 15 and len(headers) == SEGMENTS + 7 and len(reports) == SEGMENTS + 23')]:
    auth = replace(auth, old, new)

plan = '''def bind_observed_plan(packet, args):
    """Freeze the exact observed count from committed, independently parsed data.

    This only binds the native plan. Every generated source and each real
    compiler/kernel/axiom receipt is still checked by the preserved reader.
    No generator or other archived program is executed.
    """
    global SEGMENTS, MODULES, TARGETS, GENERATED
    raw = packet.get("generation/row759-cursors.json")
    data = cursor_data(raw)
    need(git(args.repository, "show", args.source_commit + ":" + PACKET +
             "/generation/row759-cursors.json") == raw,
         "observed full-cursor trace differs from the immutable candidate commit")
    SEGMENTS = data["segments"]
    MODULES = DEPENDENCIES + ["lemmas.E1052Session026b.Row759.Cursors"] + [
        "lemmas.E1052Session026b.Row759.Segment%02d" % i for i in range(SEGMENTS)] + [
        "lemmas.E1052Session026b.Row759.Final", "ExpectedTypes759"]
    TARGETS = BASE_TARGETS + ["E1052Session026b.Row759.initial", "E1052Session026b.Row759.cutoff_exact"] + [
        "E1052Session026b.Row759.segment%02d" % i for i in range(SEGMENTS)] + [
        "E1052Session026b.Row759." + name for name in ("residual_closed", "position", "accepted", "closed")] + [
        "ExpectedTypes759." + name for name in ("position_exact", "accepted_exact", "closed_exact")]
    GENERATED = MODULES[3:-1]
    need(len(MODULES) == SEGMENTS + 6 and len(TARGETS) == SEGMENTS + 23 and
         len(GENERATED) == SEGMENTS + 2, "observed complete native plan count differs")
    return {"segments": SEGMENTS, "trace": binding(raw), "source_commit": args.source_commit,
            "module_count": len(MODULES), "named_axiom_report_count": len(TARGETS),
            "canonical_command_count": 2 * SEGMENTS + 15,
            "native_object_count": SEGMENTS + 7,
            "proof_accepted_by_trace_alone": False}


'''
auth = replace(auth, 'def command_receipts(packet, prefix, commands, expected, environment, job_lines, full):',
               plan + 'def command_receipts(packet, prefix, commands, expected, environment, job_lines, full):')
auth = replace(auth, '        published = publication(packet, args, lines)',
               '        if args.source_commit is not None:\n'
               '            report["observed_native_plan"] = bind_observed_plan(packet, args)\n'
               '        published = publication(packet, args, lines)')

compile(auth, 'authentication/authenticate.py', 'exec', dont_inherit=True)
assert not any(label in auth for label in ['Row700', 'row700', 'ExpectedTypes700', 'Ordinary22133'])
# Preserve the crucial failed-prefix/full-pass boundary and every actual native
# command, strict resource, axiom, immutable-source and official header gate.
before, after = ast.parse(original.decode()), ast.parse(auth)
same_functions = ['need', 'digest', 'binding', 'unique_json', 'relative', 'natural', 'finite',
                  'stamp', 'git', 'runtime_manifest', 'runtime_check', 'native_header',
                  'lean_code', 'source_audit', 'command_receipts']
for name in same_functions:
    a = next(n for n in before.body if isinstance(n, ast.FunctionDef) and n.name == name)
    b = next(n for n in after.body if isinstance(n, ast.FunctionDef) and n.name == name)
    assert ast.get_source_segment(original.decode(), a) == ast.get_source_segment(auth, b), name
target = ROOT / 'authentication/authenticate.py'
target.write_text(auth)
metadata = {'status': 'LOCAL_READER_SYNTAX_PASSED_PEER_REVIEW_PENDING',
            'native_proof_accepted': False, 'reader_executed_on_actual_packet': False,
            'baseline_commit': BASE, 'baseline_path': OLD + 'authentication/authenticate-v2.py',
            'baseline': bind(original), 'reader': bind(auth.encode()),
            'unchanged_gate_functions': same_functions,
            'changed_scope': 'Original row759 fields and exact observed segment plan derived from the immutable candidate trace; all native acceptance gates preserved.',
            'adaptation': CHANGES}
(ROOT / 'preparation/authenticator-review-input.json').write_text(json.dumps(metadata, indent=2) + '\n')
inventory = json.loads((ROOT / 'preparation/inventory.json').read_text())
inventory['files'] = [row for row in inventory['files'] if row['path'] != 'authentication/authenticate.py']
inventory['files'].append({'path': 'authentication/authenticate.py', **bind(auth.encode())})
inventory['files'].sort(key=lambda row: row['path'])
inventory['python_syntax_checked'] = sorted(set(inventory['python_syntax_checked'] + ['authentication/authenticate.py']))
(ROOT / 'preparation/inventory.json').write_text(json.dumps(inventory, indent=2) + '\n')
print(json.dumps({'status': metadata['status'], 'reader': metadata['reader'],
                  'unchanged_gate_functions': len(same_functions), 'packet_files': len(inventory['files'])}))
