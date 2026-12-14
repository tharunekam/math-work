#!/usr/bin/env python3
"""Independent byte/value/transform review; does not run Lean or assign a proof verdict."""
import ast
import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
PACKET = ROOT / 'h3-work/runtime_review/conditional_suffix'
INPUTS = {
    'prefix': (ROOT / 'h3-inputs/H3Prefix0366.lean', '8f690ba8a34af414d2b38a0914639c00fdacd6bc', 497795),
    'core': (ROOT / 'h3-inputs/PureNumericDefault.lean', '900aa63f3c5c4f730f6bd0cf57e7bcab624fd965', 350975),
    'helpers': (ROOT / 'h3-work/numeric-suffix/NumericSuffixB3e8.lean', 'f1a291e1633d590e66435b3cea56e353d8ad1ea7', 2240),
    'tables': (ROOT / 'h3-work/numeric-suffix/NumericSuffixTablesB3e8.lean', '1b2559f003f16003018e65c6eeed20b79cf577e3', 157930),
}
PACKET_BLOBS = {
    'generate.py': '662a1e3a72e675207e247105f9809542caee3026',
    'H3ConditionalSuffixB3e8.lean': 'b352d97aa02d75ed5c4022551438035499c3a7bb',
    'manifest.json': 'f0283725dcf71997b11da7104e5028052f396b53',
}


def bind(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def spans(text, compact=False):
    # Delimit each table using its exact declaration, independently of generate.py.
    result = []
    names = ['ordinary' + str(i) for i in range(22)] + ['sixHoles0', 'sixHoles1']
    previous = -1
    for name in names:
        marker = 'def ' + name + (':List Nat:=[' if compact else ' : List Nat := [')
        require(text.count(marker) == 1, 'one exact table declaration: ' + name)
        first = text.index(marker) + len(marker)
        last = text.index(']', first)
        require(first > previous and '[' not in text[first:last], 'literal table syntax/order')
        result.append((name, first, last, text[first:last]))
        previous = last
    return result


def blank_bodies(text):
    for name, first, last, body in reversed(spans(text)):
        text = text[:first] + '<BODY_' + name + '>' + text[last:]
    return text


def main():
    recorded = {}
    contents = {}
    for name, (path, expected, size) in INPUTS.items():
        require(path.is_file() and not path.is_symlink(), 'regular source ' + name)
        b = path.read_bytes()
        recorded[name] = bind(b)
        require(recorded[name]['git_blob'] == expected and len(b) == size, 'input identity ' + name)
        contents[name] = b.decode('utf-8')
    for name, expected in PACKET_BLOBS.items():
        b = (PACKET / name).read_bytes()
        recorded[name] = bind(b)
        require(recorded[name]['git_blob'] == expected, 'packet identity ' + name)
    ast.parse((PACKET / 'generate.py').read_text())
    argv = [sys.executable, '-I', str(PACKET / 'generate.py')]
    for role, (path, _, _) in INPUTS.items():
        argv += ['--' + role, str(path)]
    argv += ['--output', str(HERE / 'H3ConditionalSuffixB3e8.lean'),
             '--manifest', str(HERE / 'manifest.json')]
    started = time.time()
    run = subprocess.run(argv, cwd=ROOT, capture_output=True, timeout=30)
    elapsed = time.time() - started
    (HERE / 'generator.stdout').write_bytes(run.stdout)
    (HERE / 'generator.stderr').write_bytes(run.stderr)
    require(run.returncode == 0, 'generator exit ' + str(run.returncode))
    require(run.stderr == b'', 'unexpected generator stderr')
    for name in ['H3ConditionalSuffixB3e8.lean', 'manifest.json']:
        require((HERE / name).read_bytes() == (PACKET / name).read_bytes(), 'reproduced bytes ' + name)

    original = contents['prefix']
    candidate = (HERE / 'H3ConditionalSuffixB3e8.lean').read_text()
    helpers = contents['helpers']
    helper_lines = helpers.splitlines()
    require(helper_lines[:3] == ['import Init', '', 'namespace E1052H3B3e8.NumericSuffix'], 'helper prelude')
    require(helper_lines[-1] == 'end E1052H3B3e8.NumericSuffix', 'helper namespace end')
    definitions = [line for line in helper_lines[3:-1] if line.strip()]
    require(len(definitions) == 25, '25 helper definition lines only')
    constants = []
    for i, line in enumerate(definitions):
        pattern = 'def c' + str(i) + r'\(n:Nat\):Nat:=n/128\*(0x[0-9a-f]+)\+(0x[0-9a-f]+)\+n%128'
        m = re.fullmatch(pattern, line)
        require(m is not None, 'pure Nat helper grammar ' + str(i))
        multiplier, suffix = (int(x, 16) for x in m.groups())
        require(multiplier >= 128 and multiplier & (multiplier - 1) == 0, 'power of two')
        require(0 <= suffix < multiplier and suffix % 128 == 0, 'suffix range')
        constants.append((multiplier, suffix))
    note = ('/- Exact certificate-value factoring: sess-20261214-0606-b3e8.\n'
            '    Checked identities: math-work Actions run 49234072528. -/\n')
    insertion = note + helpers[len('import Init\n\n'):] + '\n'
    local_open = 'open E1052H3B3e8.NumericSuffix\n'
    require(candidate.count(insertion) == 1 and candidate.count(local_open) == 1, 'unique inserted regions')
    stripped = candidate.replace(insertion, '', 1).replace(local_open, '', 1)
    require(blank_bodies(original) == blank_bodies(stripped), 'all original outside-table bytes')
    old_tables = spans(original)
    new_tables = spans(stripped)
    core_tables = spans(contents['core'])
    encoded_tables = spans(contents['tables'], compact=True)
    counts = [40] * 21 + [9, 40, 33]
    inverse = stripped
    scalar_count = helper_uses = 0
    body_records = []
    for count, old, new, core, verified in reversed(list(zip(counts, old_tables, new_tables, core_tables, encoded_tables))):
        name, first, last, body = new
        require(body == verified[3] and old[3] == core[3], 'exact original/verified table bodies ' + name)
        expressions = body.split(',')
        original_hex = old[3].split(',\n')
        require(len(expressions) == len(original_hex) == count, 'table count ' + name)
        values = []
        for expr in expressions:
            if re.fullmatch(r'0x[0-9a-f]+', expr):
                value = int(expr, 16)
            else:
                m = re.fullmatch(r'c([0-9]+) (0x[0-9a-f]+)', expr)
                require(m is not None and int(m[1]) < 25, 'factored expression grammar')
                multiplier, suffix = constants[int(m[1])]
                n = int(m[2], 16)
                value = (n // 128) * multiplier + suffix + (n % 128)
                helper_uses += 1
            values.append(value)
        require(all(re.fullmatch(r'0x[0-9a-f]+', s) for s in original_hex), 'original literal grammar')
        require(values == [int(s, 16) for s in original_hex], 'unchanged values ' + name)
        restored_body = ',\n'.join(hex(n) for n in values)
        inverse = inverse[:first] + restored_body + inverse[last:]
        scalar_count += count
        body_records.append({'name': name, 'count': count, 'original': bind(old[3].encode()),
                             'factored': bind(body.encode())})
    require(scalar_count == 922, '922 scalar coverage')
    require(inverse.encode() == original.encode(), 'independent arithmetic byte inverse')
    require(bind(inverse.encode())['sha256'] == '7a964dc11f6f285a0a4060c638e2a57cf38cb782f1679dd48db62beef9d12613', 'original SHA256')
    seam = 'section\nnamespace WitegNumericInstructions\nopen WitegForest WitegRejectedCover\n'
    require(candidate.count(seam + local_open + 'def ordinary0') == 1, 'open in original section')
    section_start = original.index(seam + 'def ordinary0')
    require(original[:section_start].endswith('end WitegNumericInstructions\nend\n\n'), 'helpers at global scope')
    section_end = original.index('\nend WitegNumericInstructions\nend\n', section_start)
    require(not re.search(r'\bc[0-9]+\b', blank_bodies(original[section_start:section_end])), 'no original cN names in affected section')
    marker = 'theorem registered_of_rows (closed : RowsClosed) :\n'
    require(original[original.index(marker):] == candidate[candidate.index(marker):], 'exact registered signature/proof/final audits')
    require(original[:original.index('section\n')] == candidate[:candidate.index('section\n')], 'imports and attribution identical')
    for row_name, count in [('ordinaryRows', 849), ('sixHoleRows', 73)]:
        pattern = r'(?m)^def ' + row_name + r' : List Nat := \[([^\]]*)\]'
        old_m, new_m = re.findall(pattern, original), re.findall(pattern, candidate)
        require(len(old_m) == 1 and old_m == new_m, 'row declaration unchanged')
        require(len(old_m[0].split(',')) == count, 'row length ' + row_name)
    require('"' not in candidate, 'current upstream double quote ban')
    require(not re.search(r'\b(sorry|admit|sorryAx|native_decide|axiom)\b', candidate), 'source proof-hole scan')
    report = {
        'schema': 'e1052-conditional-prefix-independent-review-v1',
        'reviewer': '/root/audit_prs', 'session_id': 'sess-20261214-0606-b3e8',
        'status': 'SOURCE_AND_GENERATOR_REVIEW_PASSED_CONDITIONAL_LEAN_GATE_PENDING',
        'inputs_and_packet': recorded,
        'generator_execution': {'argv': argv, 'exit_code': run.returncode, 'elapsed_seconds': elapsed,
                                'stdout': bind(run.stdout), 'stderr': bind(run.stderr)},
        'independent_arithmetic_inverse': bind(inverse.encode()),
        'all_922_values_unchanged': True, 'helper_applications': helper_uses,
        'pure_nat_helpers': 25, 'original_24_table_bodies_only_changed': True,
        'helper_namespace_and_scoped_open_are_only_insertions': True,
        'original_849_and_73_row_lists_unchanged': True,
        'registered_of_rows_signature_body_and_final_audits_unchanged': True,
        'attribution_and_imports_unchanged': True,
        'source_bytes': len(candidate.encode()), 'net_saved_bytes': len(original.encode()) - len(candidate.encode()),
        'room_below_512_KiB_bytes': 524288 - len(candidate.encode()),
        'conditional_RowsClosed_assumption_retained': True,
        'conditional_prefix_compile_run_by_reviewer': False,
        'concrete_row_proofs_supplied': 0, 'full_H3_proof': False, 'stock_verdict': None,
        'table_bindings': list(reversed(body_records)),
    }
    (HERE / 'review.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps({k: v for k, v in report.items() if k not in ['table_bindings', 'inputs_and_packet', 'generator_execution']}, indent=2))


if __name__ == '__main__':
    main()
