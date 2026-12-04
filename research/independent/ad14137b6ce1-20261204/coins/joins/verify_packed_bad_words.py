"""Audit the packed signed-count receipts against the independent Python DP."""
from hashlib import sha256
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
source_hash = sha256((HERE / 'packed_bad_words.cpp').read_bytes()).hexdigest()
checks = []
previous = None
for b in range(6, 15):
    path = HERE / f'packed-bad-budget-{b}.json'
    data = json.loads(path.read_bytes())
    rows = data['rows']
    assert data['source_sha256'] == source_hash
    assert data['budget_per_sign'] == b and data['completed']
    assert data['exact_through_width'] == data['requested_width'] == len(rows) == 120
    previous_bad = previous_states = 0
    for width, row in enumerate(rows, 1):
        bad = int(row['bad'])
        assert width == row['width'] and previous_bad <= bad <= 1 << width
        assert previous_states <= row['states'] <= min(data['state_cap'], 1 << width)
        if previous is not None:
            assert bad <= int(previous[width-1]['bad'])
        previous_bad, previous_states = bad, row['states']
    reference = HERE / f'exact-bad-budget-{b}.json'
    n = 0
    if reference.exists():
        ref = json.loads(reference.read_bytes())['rows']
        for n, (actual, expected) in enumerate(zip(rows, ref, strict=False), 1):
            assert all(actual[k] == expected[k] for k in ('width','states','bad'))
        assert n == len(ref)
    checks.append({'budget':b, 'complete_widths':len(rows),
                   'state_and_bad_rows_matched_to_python':n,
                   'states_at_width_120':rows[-1]['states'],
                   'receipt_sha256':sha256(path.read_bytes()).hexdigest()})
    previous = rows

report = {'scope':'finite signed-count arithmetic only',
          'packed_cpp_source_sha256':source_hash,
          'python_reference_source_sha256':sha256((HERE/'exact_bad_words.py').read_bytes()).hexdigest(),
          'checks':checks}
(HERE/'packed-bad-crosscheck.json').write_text(json.dumps(report, indent=2)+'\n')
print('Verified',len(checks),'budgets,',sum(c['complete_widths'] for c in checks),'rows;',
      sum(c['state_and_bad_rows_matched_to_python'] for c in checks),'independent Python row comparisons')
