import json
import math
import sys
from pathlib import Path

def verify(rows):
    assert len(rows) == 228 and len({t for t, p in rows}) == 228
    for t, p in rows:
        assert 2 <= t <= 255 and 1 < p <= 10 ** 9
        assert all(p % d for d in range(2, math.isqrt(p) + 1))
        modulus = 83339 * p
        assert (35730 * pow(10, 12460 + 83338*t, modulus) + 1) % modulus == 0
    return {"certified": len(rows), "unexcluded": sorted(set(range(2, 256)) - {t for t, p in rows})}

print(json.dumps(verify(json.loads(Path(sys.argv[1]).read_text())), sort_keys=True))
