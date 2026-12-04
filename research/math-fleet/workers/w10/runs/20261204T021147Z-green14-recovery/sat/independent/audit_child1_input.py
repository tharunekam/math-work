"""Check the child formula and the exact transformation of the native proof stream."""
from collections import Counter
from pathlib import Path
from hashlib import sha256
import gzip
import json
from check_coverage import expected

base = Path(__file__).resolve().parents[1]
cnf = base/'z3/canonical-child1-r101.cnf'
folder = base/'z3/child1-attempt1'
clauses, families = expected()
clauses[(102,)] += 1
families['extra_child1_red_101'] = 1
actual = Counter()
for line in cnf.read_bytes().splitlines():
    parts = line.split()
    if parts[0] == b'c':
        continue
    if parts[0] == b'p':
        assert parts == [b'p', b'cnf', b'217', b'13353']
        continue
    assert parts[-1] == b'0'
    actual[tuple(sorted(map(int, parts[:-1])))] += 1
assert actual == clauses
counts = Counter()
unknown = []
with gzip.open(folder/'native.drat.gz','rb') as native, gzip.open(folder/'normalized.drat.gz','rb') as normalized:
    for raw in native:
        assert raw.endswith(b'0\n')
        if raw.startswith(b'i '):
            lits = tuple(map(int,raw.split()[1:-1]))
            if tuple(sorted(lits)) in clauses:
                counts['exact_input'] += 1
                continue
            counts['nonoriginal_input'] += 1
            unknown.append(list(lits))
            raw = raw[2:]
        else:
            counts['deletion' if raw.startswith(b'd ') else 'addition'] += 1
        assert normalized.readline() == raw
    assert normalized.readline() == b'' and raw == b'0\n'
print(json.dumps(dict(counts=counts,child_CNF_families=families,sha256=sha256(cnf.read_bytes()).hexdigest(),signed_nonoriginal_input_rows=unknown,all_remaining_lines_match_in_order=True,final_record_empty=True),indent=2))
