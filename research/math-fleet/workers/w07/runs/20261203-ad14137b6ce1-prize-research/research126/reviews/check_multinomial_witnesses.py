"""Independent arithmetic replay of saved multinomial witnesses, not maxima."""
from datetime import datetime, timezone
from pathlib import Path
from math import factorial, gcd, prod
from itertools import combinations
from functools import reduce
import hashlib
import json
import time

root = Path(__file__).resolve().parents[1]
data_path = root / 'experiments/multinomial-results.jsonl'
source_path = root / 'experiments/multinomial-scan.py'
started = datetime.now(timezone.utc).isoformat()
clock = time.monotonic()
data = data_path.read_bytes()
rows = [json.loads(line) for line in data.splitlines()]
checks = []

def factor(n):
    support = set()
    d = 2
    while d <= n // d:
        while n % d == 0:
            support.add(d)
            n //= d
        d += 1
    if n > 1:
        support.add(n)
    return support

for row in rows:
    values = []
    for item in row['witness']:
        parts = item['partition']
        n = item['order']
        assert 1 <= n <= row['D'] and sum(parts) == n
        assert all(isinstance(x, int) and x > 0 for x in parts)
        value = factorial(n) // prod(factorial(x) for x in parts)
        assert value == int(item['value'])
        assert (n*n - sum(x*x for x in parts)) // 2 == item['degreeAtLabel']
        values.append(value)
    assert len(set(values)) == row['cliqueSize']
    common = reduce(gcd, values)
    assert common == int(row['commonGCD'])
    reduced = [v // common for v in values]
    assert reduced == list(map(int, row['gcdReducedValues']))
    # Factoring the small primitive sums independently also accounts for
    # each pair's gcd, whose own primes are stripped separately below.
    support, normalized = set(), set()
    for a, b in combinations(reduced, 2):
        pair_gcd = gcd(a, b)
        normalized |= factor(pair_gcd) | factor((a+b)//pair_gcd)
    support = normalized | factor(common)
    assert sorted(normalized) == row['gcdReducedPairSumPrimeSupport']
    assert sorted(support) == row['pairSumPrimeSupport']
    assert max(support) <= row['y']
    maximum_primitive = max((a+b)//gcd(a,b) for a,b in combinations(values,2))
    assert maximum_primitive == int(row['largestPrimitivePairSum'])
    checks.append({'D': row['D'], 'y': row['y'], 'vertices': len(values),
                   'prime_support': sorted(support), 'witness_verified': True,
                   'source_reports_maximum': row['maximumProved']})

result = {'schema_version': 1, 'reviewer': 'root', 'started_at': started,
          'finished_at': datetime.now(timezone.utc).isoformat(),
          'elapsed_seconds': time.monotonic() - clock,
          'input_sha256': hashlib.sha256(data).hexdigest(),
          'search_source_sha256': hashlib.sha256(source_path.read_bytes()).hexdigest(),
          'review_source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
          'input_unchanged': data_path.read_bytes() == data,
          'witnesses': checks,
          'scope': 'Independent exact arithmetic replay of all eight saved witnesses. Search maxima were code-reviewed but not independently rerun by this checker. No Lean or root proof.'}
assert result['input_unchanged']
(root / 'reviews/multinomial-independent-receipt.json').write_text(json.dumps(result, indent=2)+'\n')
print(json.dumps({'witnesses_verified': len(checks), 'elapsed_seconds': result['elapsed_seconds'],
                  'input_sha256': result['input_sha256'], 'scope': result['scope']}))
