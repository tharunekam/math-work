from bisect import bisect_left, bisect_right
from hashlib import sha256
from pathlib import Path
import json

F = [0, 1]
for k in range(2, 24005):
    F.append(F[-1] + F[-2])
S = [x*x for x in F]
checks = {'ordinary_range_queries': 0, 'square_range_queries': 0, 'identity_checks': 0, 'rectangle_endpoint_checks': 0}
for t in range(5, 1001):
    a, b = S[t], S[t-3]
    assert a - F[2*t-2] == S[t-2]
    assert 2*F[2*t-3] - a == b
    assert F[2*t-1] >= a+b
    assert S[t+1] - S[t] >= a+b
    checks['identity_checks'] += 4
    lo, hi = a+1, a+b-1
    if lo <= hi:
        for k in range(3, 2*t+1):
            assert bisect_left(F, F[k]-hi, 2, k) == bisect_right(F, F[k]-lo, 2, k)
            checks['ordinary_range_queries'] += 1
        for k in range(3, t+1):
            assert bisect_left(S, S[k]-hi, 2, k) == bisect_right(S, S[k]-lo, 2, k)
            checks['square_range_queries'] += 1
for L in range(8, 6001):
    # Monotonicity reduces every admissible u, s, t to these endpoint tests.
    assert F[2*L] > F[L]
    assert F[3*L]-2 < S[3*L]
    assert S[3*L+4]-S[3*L+3] > F[3*L]-F[2*L]
    checks['rectangle_endpoint_checks'] += 3
print(json.dumps({'scope':'Independent exact Python bisection and endpoint replay; no analytic or Lean verification', 'source_sha256':sha256(Path(__file__).read_bytes()).hexdigest(), 'checks':checks, 'exit':0}, indent=2))
