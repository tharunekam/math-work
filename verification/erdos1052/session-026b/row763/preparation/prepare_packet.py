#!/usr/bin/env python3
"""Adapt original row parameters in the accepted row765 complete-cursor controls."""
import ast, hashlib, io, json, re, subprocess, tokenize
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OLD = ROOT.parent / 'row765'
REPO = ROOT.parents[1] / 'e1052-worktree'
BASE = '3161d24cfa0695c5ff575aaed0df44820e826b48'
CLAIM = '305439ed2ffc167d2a14e700c1ca23152123c00b'
OLD_CLAIM = '51dc663efd59a08283aa81890889fff1f8e10d61'
SOURCE = '61fa3e91347285df3e135ed9ecc204f34b9a0f56'
SESSION = 'sess-20261214-0607-026b'
SCOPE = 'h3_ordinary7229_row763_segmented_026b'
OLD_PREFIX = 'verification/erdos1052/session-026b/row765/'
FILES, CHANGES = [], []
old_inventory = json.loads((OLD / 'preparation/inventory.json').read_text())
old_bindings = {row['path']: row for row in old_inventory['files']}

def binding(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def old(path):
    raw = (OLD / path).read_bytes()
    expected = old_bindings[path]
    assert binding(raw) == {key: expected[key] for key in ('bytes', 'sha256', 'git_blob')}, path
    assert subprocess.check_output(['git', 'rev-parse', BASE + ':' + OLD_PREFIX + path], cwd=REPO, text=True).strip() == expected['git_blob'], path
    return raw

def write(path, raw):
    raw = raw.encode() if isinstance(raw, str) else raw
    destination = ROOT / path
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(raw)
    assert path not in FILES
    FILES.append(path)
    return binding(raw)

def replace(source, before, after, required=True):
    count = source.count(before)
    if required:
        assert count, (before, after)
    if count:
        CHANGES.append({'old': before, 'new': after, 'occurrences': count})
    return source.replace(before, after)

def assignment(source, name, expression):
    matches = [node for node in ast.parse(source).body if isinstance(node, ast.Assign) and len(node.targets) == 1
               and isinstance(node.targets[0], ast.Name) and node.targets[0].id == name]
    assert len(matches) == 1, name
    node = matches[0]
    lines = source.splitlines(keepends=True)
    lines[node.lineno - 1:node.end_lineno] = [name + ' = ' + expression + '\n']
    CHANGES.append({'assignment': name, 'new': expression})
    return ''.join(lines)

def value(source, name):
    node = next(node for node in ast.parse(source).body if isinstance(node, ast.Assign)
                and isinstance(node.targets[0], ast.Name) and node.targets[0].id == name)
    return ast.literal_eval(node.value)

def names(source):
    for before, after in [('ExpectedTypes765', 'ExpectedTypes763'), ('Row765', 'Row763'), ('row765', 'row763'),
                          ('ROW765', 'ROW763'), ('row 765', 'row 763'), ('Ordinary5749', 'Ordinary7229'),
                          ('ordinary5749', 'ordinary7229'), ('packed765', 'packed763'), ('packet765', 'packet763'),
                          ('position96', 'position152')]:
        source = replace(source, before, after, False)
    return source

def python_numbers(source):
    # Standalone identity, exact-cutoff and minimum-chunk literals only.
    # The only three old35 tokens are the dynamic minimum-bound checks.
    mapping = {'765': '763', '5749': '7229', '96': '152', '1120': '1131',
               '4398046511104': '562949953421312', '35': '36'}
    tokens = []
    for token in tokenize.generate_tokens(io.StringIO(source).readline):
        if token.type == tokenize.NUMBER and token.string in mapping:
            CHANGES.append({'numeric_token': token.string, 'new': mapping[token.string], 'line': token.start[0]})
            token = tokenize.TokenInfo(token.type, mapping[token.string], token.start, token.end, token.line)
        tokens.append(token)
    return tokenize.untokenize(tokens)

def counts(source):
    for before, after in [('Counter({0: 95, 1: 392, 8: 633})', 'Counter({0: 78, 1: 342, 8: 711})'),
                          ('{"0": 95, "1": 392, "8": 633}', '{"0": 78, "1": 342, "8": 711}')]:
        source = replace(source, before, after, False)
    return source

original = (ROOT / 'selection/CellOrdinary7229.lean').read_bytes()
original_binding = binding(original)
assert original_binding == {'bytes': 1365, 'sha256': '5803f7526d4f6308572f556e18870e963e0d4aa3ea556318d196d2d8fc159a6d', 'git_blob': 'aba1cd920469f20e4c69d5fef792f868c2bf4234'}
words = re.findall(rb'0x[0-9a-f]+', original)
assert len(words) == 2 and words[0] == words[1]
certificate = words[0].decode()
old_certificate = re.search(r'0x[0-9a-f]+', old('generation/GenerateRow765.lean').decode())[0]
word, digits = int(certificate, 16) >> 7, []
while word:
    if word & 1:
        digits.append(8)
        word >>= 1
    else:
        digits.append(1 if word & 2 else 0)
        word >>= 2
action_counts = {str(key): digits.count(key) for key in (0, 1, 8)}
assert len(digits) == 1131 and action_counts == {'0': 78, '1': 342, '8': 711}
assert int(certificate, 16) % 128 == 49 and (len(digits) + 31) // 32 == 36
contract = (ROOT.parent / 'review-763/ExpectedTypes763.lean').read_bytes()
contract_binding = binding(contract)
assert contract_binding == {'bytes': 2143, 'sha256': '01e6b07c70607e7fd1e79876ce3e031f75912b56517d1a5c8bba71df985c6b5e', 'git_blob': 'f44bd187a963390038f7ead34fcd5049963c6a8d'}
preserved = ['inputs/PureNumericDefault.lean', 'inputs/Composition.lean', 'inputs/Adapter.lean',
             'harness/verify.py', 'harness/setup_runtime.py', 'harness/accepted-runtime-manifest.json', 'authentication/lean-module.cpp']
for path in preserved:
    write(path, old(path))
write('inputs/CellOrdinary7229.lean', original)
write('review/ExpectedTypes763.lean', contract)

generator = names(old('generation/GenerateRow765.lean').decode())
for before, after in [(OLD_CLAIM, CLAIM), (old_certificate, certificate), ('\\"row\\":765', '\\"row\\":763'),
                      ('\\"w\\":5749', '\\"w\\":7229'), ('\\"position\\":96', '\\"position\\":152'),
                      ('cut != 4398046511104', 'cut != 562949953421312'),
                      ('actionCount != 1120', 'actionCount != 1131'), ('filter 5749 53 .ordinary', 'filter 7229 53 .ordinary')]:
    generator = replace(generator, before, after)
generator_binding = write('generation/GenerateRow763.lean', generator)
emitter = counts(python_numbers(names(old('generation/generate_modules.py').decode())))
emitter = assignment(emitter, 'PACKED', repr(certificate))
for before, after in [('makeConfig 5749 53', 'makeConfig 7229 53'), ('fastTable 5749 53', 'fastTable 7229 53'),
                      ('filter 5749 53', 'filter 7229 53'), ('ordinaryRows[96]? = some 5749', 'ordinaryRows[152]? = some 7229'),
                      ('ordinaryCells[96]?', 'ordinaryCells[152]?'), ('test .ordinary 5749', 'test .ordinary 7229'),
                      ('test_of_residual .ordinary 5749', 'test_of_residual .ordinary 7229'), ('searchMode 5749 53', 'searchMode 7229 53')]:
    emitter = replace(emitter, before, after)
emitter_binding = write('generation/generate_modules.py', emitter)

generate = counts(python_numbers(names(old('harness/generate.py').decode())))
generate = assignment(generate, 'CLAIM', repr(CLAIM))
generate = assignment(generate, 'PACKED', 'int(' + repr(certificate[2:]) + ', 16)')
pinned = []
for source, destination, size, digest, blob in value(old('harness/generate.py').decode(), 'PINNED'):
    source, destination = names(source), names(destination)
    item = (original_binding if 'CellOrdinary7229' in source else contract_binding if 'ExpectedTypes763' in source
            else generator_binding if 'GenerateRow763' in source else emitter_binding if source.endswith('generate_modules.py')
            else {'bytes': size, 'sha256': digest, 'git_blob': blob})
    pinned.append((source, destination, item['bytes'], item['sha256'], item['git_blob']))
generate = assignment(generate, 'PINNED', repr(pinned))
generate_binding = write('harness/generate.py', generate)
old_fixed = value(old('harness/build_manifest.py').decode(), 'FIXED')
fixed = {names(key): item for key, item in old_fixed.items()}
fixed['ExpectedTypes763.lean'] = contract_binding
fixed['original/CellOrdinary7229.lean'] = original_binding
builder = counts(python_numbers(names(old('harness/build_manifest.py').decode())))
for name, expression in [('CLAIM', repr(CLAIM)), ('FIXED', repr(fixed)), ('GENERATOR_CONTROL_SHA', repr(generate_binding['sha256']))]:
    builder = assignment(builder, name, expression)
for before, after in [('table index 96', 'table index 152'), ('base 5749', 'base 7229'), ('"cutoff_exponent": 42', '"cutoff_exponent": 49'),
                      (old_fixed['original/CellOrdinary5749.lean']['git_blob'], original_binding['git_blob']),
                      (old_fixed['ExpectedTypes765.lean']['git_blob'], contract_binding['git_blob'])]:
    builder = replace(builder, before, after)
builder_binding = write('harness/build_manifest.py', builder)
publisher = python_numbers(names(old('harness/publish_owned.py').decode()))
publisher = assignment(publisher, 'CLAIM_COMMIT', repr(CLAIM))
publisher = assignment(publisher, 'GENERATOR_CONTROL_SHA', repr(generate_binding['sha256']))
for before, after in [('row[ _-]?765', 'row[ _-]?763'), ('packet[ _-]?765', 'packet[ _-]?763'),
                      ('(?:row|packet)[ _-]?765', '(?:row|packet)[ _-]?763'), ('(?<![0-9])5749(?![0-9])', '(?<![0-9])7229(?![0-9])')]:
    publisher = replace(publisher, before, after)
publisher_binding = write('harness/publish_owned.py', publisher)
workflow_binding = write('harness/prepared-workflow.yml', names(old('harness/prepared-workflow.yml').decode()))
reader = counts(python_numbers(names(old('authentication/authenticate.py').decode())))
for name, expression in [('CLAIM', repr(CLAIM)), ('FIXED', repr(fixed)), ('PACKED_WORD', 'int(' + repr(certificate) + ', 16)'),
                        ('BUILDER', repr(builder_binding['sha256'])), ('ORCHESTRATOR', repr(generate_binding['sha256'])),
                        ('WORKFLOW', repr(workflow_binding['sha256'])), ('PUBLISHER', repr(publisher_binding['sha256'])),
                        ('GENERATOR_SHA256', repr(generator_binding['sha256'])), ('EMITTER_SHA256', repr(emitter_binding['sha256']))]:
    reader = assignment(reader, name, expression)
for before, after in [('table index 96', 'table index 152'), ('base 5749', 'base 7229'),
                      ('ordinaryRows[96]? = some 5749', 'ordinaryRows[152]? = some 7229'), ('ordinaryCells[96]?', 'ordinaryCells[152]?'),
                      ('Mode.ordinary 5749', 'Mode.ordinary 7229'), ('searchMode 5749 53', 'searchMode 7229 53'),
                      ('data["cutoff"] == 2 ** 42 and PACKED_WORD % 128 == 42', 'data["cutoff"] == 2 ** 49 and PACKED_WORD % 128 == 49')]:
    reader = replace(reader, before, after)
reader_binding = write('authentication/authenticate.py', reader)

input_binding = json.loads(old('generation/input-binding.json'))
input_binding.update(schema='e1052-row763-generation-inputs-v1', claim_commit=CLAIM, claim_scope=SCOPE,
    accepted_control_baseline_commit=BASE,
    original={'commit': SOURCE, 'path': 'lemmas/E1052H3Ced9/remaining/CellOrdinary7229.lean', **original_binding, 'namespace': 'E1052H3Ced9.Remaining.Ordinary7229'},
    exact_row={'packet_index': 763, 'mode': 'ordinary', 'base': 7229, 'exponent': 53, 'table_index': 152, 'packed': certificate,
               'cutoff_exponent': 49, 'cutoff': str(2**49), 'encoded_actions': 1131, 'action_counts': action_counts,
               'segment_fuel': 32, 'segments': None, 'min_segments': 36, 'max_segments': 64,
               'terminal_cursor': [[], 0], 'continue_after_zero_code': True},
    generator=generator_binding, emitter=emitter_binding, independent_contract=contract_binding)
input_binding['historical_failure'].update(elapsed_seconds=87.93763, peak_rss_kib=5121380)
input_binding['credit'] = ('Original Witeg/PureNumericDefault contributors, d425/324f/ced9/f2f3,7a76 full-cursor segmentation, '
                           'df99 row718 bounded dynamic producer, and accepted026b row765 controls.')
write('generation/input-binding.json', json.dumps(input_binding, indent=2) + '\n')
readme = f'''# Exact original E1052 row763 packet

Session `{SESSION}` owns `{SCOPE}`, claimed at `{CLAIM}`. This inert packet retains ordinary7229, table index152, search exponent53, cutoff2^49 and the complete original packed certificate. No generation, native proof or actual segment count has yet been observed.

Original `{SOURCE}:lemmas/E1052H3Ced9/remaining/CellOrdinary7229.lean`:1365bytes, SHA256 `{original_binding['sha256']}`. Its genuine historical monolithic kernel-memory failure after87.93763seconds under-M5000 is preserved. All original position/accepted/closed types and configuration, state and residual guards remain unchanged, without added premises.

Accepted row765 controls at `{BASE}` supply full-cursor fuel32 segmentation. The original1131 encoded instructions have counts0:78,1:342,8:711;36 is only the minimum chunk count. The bounded producer continues pending work after code0 to exactly([],0), failing closed above64 segments. ActualN is fixed by committed observed cursors before the canonical gate.

Each complete transition is proved with decide +kernel and composed through the unchanged original residual adapter. ExpectedTypes763 independently repeats the full original literal position, accepted and closed types. Seven dependency/verifier/runtime/serializer files remain byte-identical. The exact genuine Lean4.33.1 runtime includes all3811 authenticated entries; compiler and separate kernel use unchanged single-thread, synchronous, warning-as-error,3500MiB and300second limits. Standard axioms are restricted to propext,Classical.choice,Quot.sound. For actualN there areN+2 candidate files,N+6 compiled source modules,N+7 native objects/replays,N+23 named audits,2N+15 commands and3 literal contracts.

The prepared workflow is inert until a separate reviewed activation of `.github/workflows/e1052-row763-026b.yml`. Source publication precedes native checking; exact current ownership, concurrent Git pull/rebase and nonforced push guards remain intact. Complete artifact/source/raw-stream authentication and independent actual review precede release. This finite row asserts no whole-H3, stock checker, upstream submission or merge result. Preserve all original Witeg/PureNumericDefault,d425/324f/ced9/f2f3,7a76,df99 and026b attribution and every peer scope.
'''
write('README.md', readme)
for path in FILES:
    if path.endswith('.py'):
        compile((ROOT / path).read_text(), path, 'exec')
rows = [{'path': path, **binding((ROOT / path).read_bytes())} for path in sorted(FILES)]
assert len(rows) == 18
inventory = {'status': 'LOCAL_INERT_PACKET_SYNTAX_PASSED_NATIVE_PENDING', 'session_id': SESSION, 'baseline': BASE,
             'claim_commit': CLAIM, 'row': 763, 'exact_row': input_binding['exact_row'],
             'expected_gate_formulas': input_binding['expected_gate_formulas'], 'preserved_paths_byte_identical': preserved,
             'files': rows, 'lean_executed': False}
(ROOT / 'preparation/inventory.json').write_text(json.dumps(inventory, indent=2) + '\n')
(ROOT / 'preparation/adaptation-log.json').write_text(json.dumps({'baseline': BASE, 'changes': CHANGES}, indent=2) + '\n')
print(json.dumps({'status': inventory['status'], 'files': len(rows), 'generator': generator_binding,
                  'emitter': emitter_binding, 'reader': reader_binding, 'contract': contract_binding}))
