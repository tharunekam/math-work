#!/usr/bin/env python3
"""Independent source-only review of the separately gated integrated BPE prefix."""
import hashlib
import importlib.util
import json
import re
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
PREFIX = WORK / 'prefix-actual-review-b3e8'
NUMERIC = WORK / 'runtime_review/packing_gate/sources'
INPUTS = {
    'pruned': PREFIX / 'pruned/text/modules/H3PrunedConditionalB3e8.lean',
    'base': PREFIX / 'base/text/modules/H3ConditionalSuffixB3e8.lean',
    'pruning_delta': PREFIX / 'pruned/text/source-transform.json',
    'original': PREFIX / 'base/text/inherited-H3Prefix0366.lean',
    'core': NUMERIC / 'PureNumericDefault.lean',
    'helpers': NUMERIC / 'NumericPackingB3e8.lean',
    'tables': NUMERIC / 'NumericPackingTablesB3e8.lean',
}

def meta(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

def load_python(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

manifest = json.loads((HERE / 'manifest.json').read_bytes())
source_b = (HERE / 'H3PrunedPackingB3e8.lean').read_bytes()
contract_b = (HERE / 'PrunedPackingContractB3e8.lean').read_bytes()
generator_b = (HERE / 'generate.py').read_bytes()
builder_b = (HERE / 'build_contract.py').read_bytes()
assert meta(generator_b)['git_blob'] == '972506fbc7feec2e6fc323582c61b335e5646975'
assert meta(builder_b)['git_blob'] == '17438d77b4b6b895309d69e859db60271d40bc3f'
assert meta(source_b)['git_blob'] == '65aad54fb775472b5aa1b0f8918bfb7a9ed43c28'
assert meta(contract_b)['git_blob'] == 'a61f289f601da7fbef2b14c895a424d27527adb3'
raw = {role: path.read_bytes() for role, path in INPUTS.items()}
for role, b in raw.items():
    assert meta(b) == manifest['inputs'][role], role

commands = []
for name, argv in [
    ('source-generator', [sys.executable, '-I', str(HERE / 'generate.py')] +
     [arg for role, path in INPUTS.items() for arg in ['--' + role.replace('_', '-'), str(path)]]),
    ('independent-contract-builder', [sys.executable, '-I', str(HERE / 'build_contract.py'),
                                      '--original', str(INPUTS['original'])]),
]:
    start = time.monotonic()
    process = subprocess.run(argv, capture_output=True, timeout=60)
    stdout, stderr = HERE / (name + '.stdout'), HERE / (name + '.stderr')
    stdout.write_bytes(process.stdout)
    stderr.write_bytes(process.stderr)
    record = {'name': name, 'argv': argv, 'exit_code': process.returncode,
              'elapsed_seconds': time.monotonic() - start,
              'stdout': meta(process.stdout), 'stderr': meta(process.stderr)}
    commands.append(record)
    assert process.returncode == 0 and process.stderr == b'', record
generated, regenerated_manifest = load_python(HERE / 'generate.py', 'owned_generator').build(raw)
assert generated == source_b and regenerated_manifest == manifest
built, records, audits = load_python(HERE / 'build_contract.py', 'literal_builder').build(raw['original'])
assert built == contract_b and len(audits) == 27 and len(records) == 24
assert json.loads((HERE / 'independent-contract-builder.stdout').read_bytes()) == json.loads((HERE / 'contract-source.json').read_bytes())

# A separate byte correspondence checker, independent of the generator's helpers.
text = source_b.decode()
old = raw['pruned'].decode()
old_start = old.index('/- Exact certificate-value factoring: sess-20261214-0606-b3e8.\n')
old_end = old.index('end E1052H3B3e8.NumericSuffix\n\n', old_start) + len('end E1052H3B3e8.NumericSuffix\n\n')
old_block = old[old_start:old_end]
new_start = text.index('/- Exact natural-number certificate representation: sess-20261214-0606-b3e8.\n')
new_end = text.index('end E1052H3B3e8.NumericPacking\n\n', new_start) + len('end E1052H3B3e8.NumericPacking\n\n')
new_block = text[new_start:new_end]
old_open, new_open = 'open E1052H3B3e8.NumericSuffix\n', 'open E1052H3B3e8.NumericPacking\n'
assert old.count(old_block) == text.count(new_block) == old.count(old_open) == text.count(new_open) == 1
helper = raw['helpers'].decode()
helper_namespace = helper[helper.index('namespace E1052H3B3e8.NumericPacking\n'):]
assert new_block.endswith(helper_namespace + '\n')
assert re.findall(r'(?m)^def (\w+)', new_block) == ['unpack', 'd']
assert re.findall(r'(?m)^def (\w+)', old_block) == ['c' + str(i) for i in range(25)]
assert not re.search(r'(?m)^(?:import|set_option|axiom|unsafe|macro|elab)\b', new_block)
table_pattern = re.compile(r'(?m)^(def (ordinary\d+|sixHoles\d+) : List Nat := \[)([^\]]*)(\])')
names = [f'ordinary{i}' for i in range(22)] + ['sixHoles0', 'sixHoles1']
counts = [40] * 21 + [9, 40, 33]
tables = list(table_pattern.finditer(text))
old_tables = list(table_pattern.finditer(old))
literal_tables = list(table_pattern.finditer(raw['original'].decode()))
assert [m[2] for m in tables] == [m[2] for m in old_tables] == [m[2] for m in literal_tables] == names
normalize = lambda s: table_pattern.sub(lambda m: m[1] + '<body:' + m[2] + '>' + m[4], s)
assert normalize(text.replace(new_block, '').replace(new_open, '')) == normalize(old.replace(old_block, '').replace(old_open, ''))
assert 'NumericSuffix' not in text and not re.search(r'\bc(?:[0-9]|1[0-9]|2[0-4])\b', text)

# Independently decode the complete 922-value corpus by reconstructing hexadecimal
# strings from low-nine-bit dictionary tokens, rather than using generator.decode.
dictionary_literals = re.findall(r'let z := \((0x[0-9a-f]+) >>>', new_block)
assert len(dictionary_literals) == 1
dictionary = int(dictionary_literals[0], 16)
dictionary_words = [(dictionary // 2 ** (36 * i)) % 2 ** 36 for i in range(512)]
entries = []
for word in dictionary_words:
    length, payload = word % 16, word // 16
    assert 1 <= length <= 8 and payload < 16 ** length
    entries.append(format(payload, '0' + str(length) + 'x'))
decoded_bodies = {}
decoded_count = 0
for actual, literal, count in zip(tables, literal_tables, counts):
    expressions = actual[3].split(',')
    original_values = [int(x.strip(), 16) for x in literal[3].split(',')]
    assert len(expressions) == len(original_values) == count
    values = []
    for expression, expected in zip(expressions, original_values):
        m = re.fullmatch(r'd (0x[0-9a-f]+)', expression)
        assert m
        code = int(m[1], 16)
        pieces = []
        while code > 1:
            token, code = code % 512, code // 512
            pieces.append(entries[token])
        assert code == 1
        value = int(''.join(reversed(pieces)), 16)
        assert value == expected
        values.append(value)
        decoded_count += 1
    decoded_bodies[actual[2]] = ',\n'.join(hex(n) for n in values)
assert decoded_count == 922

# Reconstruct the accepted pruned representation using its exact old list bodies,
# undo the independently accepted pruning, and use decoded integers for original.
old_bodies = {m[2]: m[3] for m in old_tables}
pruned_inverse = table_pattern.sub(lambda m: m[1] + old_bodies[m[2]] + m[4],
    text.replace(new_block, old_block).replace(new_open, old_open)).encode()
assert pruned_inverse == raw['pruned']
base_inverse = pruned_inverse
delta = json.loads(raw['pruning_delta'])
for removal in reversed(delta['removals']):
    at = removal['candidate_byte_position_at_removal']
    removed = removal['removed_text'].encode()
    assert len(removed) == removal['bytes'] and hashlib.sha256(removed).hexdigest() == removal['sha256']
    base_inverse = base_inverse[:at] + removed + base_inverse[at:]
assert base_inverse == raw['base']
original_inverse = table_pattern.sub(lambda m: m[1] + decoded_bodies[m[2]] + m[4],
    base_inverse.decode().replace(old_block, '').replace(old_open, '')).encode()
assert original_inverse == raw['original']

# The independent contract differs from the already accepted pruned literal
# contract only in its import and its own namespace, retaining all 27 proofs.
accepted_contract = (PREFIX / 'pruned/text/modules/PrunedConditionalContractB3e8.lean').read_bytes().decode()
expected_contract = accepted_contract.replace('H3PrunedConditionalB3e8', 'H3PrunedPackingB3e8').replace('E1052H3B3e8.PrunedConditionalContract', 'E1052H3B3e8.PrunedPackingContract')
assert expected_contract.encode() == contract_b
assert len(source_b) == 458717 and 524288 - len(source_b) == 65571
assert len(raw['pruned']) - len(source_b) == 6498
report = {
    'schema': 'e1052-integrated-bpe-prefix-independent-source-review-v1',
    'session_id': 'sess-20261214-0606-b3e8', 'reviewer': '/root/audit_prs',
    'status': 'SOURCE_TRANSFORMATION_AND_LITERAL_CONTRACTS_REPRODUCED_OWN_LEAN_GATE_PENDING',
    'source': meta(source_b), 'generator': meta(generator_b), 'literal_builder': meta(builder_b),
    'literal_contract': meta(contract_b), 'source_manifest': meta((HERE / 'manifest.json').read_bytes()),
    'commands': commands, 'complete_922_value_redecoding': True,
    'all24_table_partitions_original': True, 'old_owned_helper_count': 25, 'new_pure_Nat_helper_count': 2,
    'remaining_original_non_table_bytes_preserved': True, 'attribution_imports_global_options_preserved': True,
    'retired_helper_references': 0, 'literal_contract_is_exact_renamed_accepted_contract': True,
    'recovered_sources': {'pruned': meta(pruned_inverse), 'base': meta(base_inverse), 'original': meta(original_inverse)},
    'whole_source_bytes': len(source_b), 'saving_from_verified_pruned_bytes': 6498, 'source_headroom_bytes': 65571,
    'actual_numeric_review': 'ef08684834477437b255a1a68b6ac622cca1320d',
    'actual_base_pruned_review': 'ac0a0210d914f3c2910014af0d1319c56a0b7810',
    'new_Lean_jobs': 0, 'ref_writes': 0, 'concrete_row_closures_supplied': 0,
    'full_H3_proof': False, 'stock_verdict': None,
    'remaining_gate': 'Fresh complete integrated-prefix and literal-contract strict Mathlib compiles, independent kernels and all32 named allowed-axiom audits. Numeric-only or earlier representation success is not an integrated Lean verdict.',
}
(HERE / 'review.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps({k: report[k] for k in ['status', 'source', 'literal_contract', 'saving_from_verified_pruned_bytes', 'source_headroom_bytes', 'new_Lean_jobs']}, indent=2))
