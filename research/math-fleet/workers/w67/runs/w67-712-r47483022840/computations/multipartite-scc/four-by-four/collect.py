"""Validate all class records and preserve the complete exact checker outputs."""
from pathlib import Path
from hashlib import sha1, sha256
import json
import subprocess
import sys

root = Path(__file__).resolve().parent
coefficient = int(sys.argv[1])

def blob(path):
    data = path.read_bytes()
    return sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def invoke(command):
    command = list(map(str, command))
    run = subprocess.run(command, text=True, capture_output=True)
    assert run.returncode == 0 and not run.stderr, (run.stdout, run.stderr)
    return dict(command=command, stdout=run.stdout, stderr=run.stderr,
                exit_status=run.returncode)

classification = invoke(['python', root / 'classify.py'])
types = json.loads(classification['stdout'])
assert types == json.loads((root / 'types.json').read_bytes())
assert types['reduced_types'] == 20
independent = invoke(['python', root / 'audit_classification.py'])
source = blob(root / 'check.cpp')
roster = blob(root / 'types.txt')
binary = sha256((root / 'check').read_bytes()).hexdigest()
runs = []
totals = [0] * 6
maximum_depth = 0
for case in types['types']:
    code = case['code']
    record = json.loads((root / f'parts-{coefficient}/{code}.json').read_bytes())
    assert list(map(int, record['command'][2:])) == [code, coefficient, 16]
    assert record['source'] == source and record['roster'] == roster
    assert record['binary_sha256'] == binary
    assert record['exit_status'] == 0 and not record['stderr']
    model, k, roots, nodes, bernstein, short, splits, polars, depth = map(
        int, record['stdout'].split())
    assert (model, k, roots) == (code, coefficient, 147456)
    assert roots + 2 * splits == nodes == bernstein + short + splits
    assert depth <= 16
    counts = [roots, nodes, bernstein, short, splits, polars]
    totals = [a + b for a, b in zip(totals, counts, strict=True)]
    maximum_depth = max(maximum_depth, depth)
    runs.append(record)
assert totals[0] == 20 * 147456
keys = ['root_products', 'visited_products', 'bernstein_leaves',
        'short_mass_leaves', 'bisections', 'polar_evaluations']
sources = ['classify.py', 'audit_classification.py', 'check.cpp',
           'run.py', 'collect.py']
report = dict(
    sources={name: blob(root / name) for name in sources},
    classification=classification,
    independent_classification=independent,
    compiler_version=invoke(['g++', '--version']),
    build_command=['g++', '-pipe', '-O3', '-std=c++20',
                   str(root / 'check.cpp'), '-o', str(root / 'check')],
    build_exit_status=0, build_stdout='', build_stderr='',
    binary_sha256=binary,
    aggregate={**dict(zip(keys, totals, strict=True)),
               'maximum_depth': maximum_depth}, runs=runs)
receipt = root / f'receipt-{coefficient}.json'
receipt.write_text(json.dumps(report, indent=2) + '\n')
print(blob(receipt), report['aggregate'])
