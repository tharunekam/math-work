"""Independent integer check of the bounded scalar table and factorization."""
import hashlib
import json
import math
from pathlib import Path

def choose(n, k):
    return math.comb(n, k) if 0 <= k <= n else 0

margins, identities = [], 0
for g in range(2, 40):
    for d in range(2, 2 * g + 1):
        den = g ** d
        c = choose(d, 2)
        slope_numerator = g * (g - 1) ** d + (d - g) * den
        margin = slope_numerator * (17 + 31 * (g - 1)) - 17 * c * den
        assert margin >= 0
        margins.append(margin)
        for u in range(g + 1):
            top = choose(2 * u, d)
            old = (g - u) * top + u * choose(2 * u - 2, d)
            gap_numerator = g * (g - 1) ** d * top - den * old
            factored = choose(max(2 * u - 2, 0), d - 2) * u * (
                (2 * u - 1) * slope_numerator - c * den)
            assert c * gap_numerator == factored
            identities += 1
contents = json.dumps(margins, separators=(',', ':')).encode()
record = {'scope': 'auxiliary integer cross-check', 'g_bounds': [2, 39],
          'scalar_margins': len(margins), 'factorizations': identities,
          'minimum_integer_margin': min(margins),
          'margins_sha256': hashlib.sha256(contents).hexdigest(),
          'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
Path(__file__).with_name('dense-integer-receipt.json').write_text(json.dumps(record, indent=2) + '\n')
print(record)
