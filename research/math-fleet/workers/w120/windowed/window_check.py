"""Cross-check all 391 relative-exponent windows used by the formal certificate."""
import hashlib
import json
from math import prod
from time import perf_counter

PEAK_INDEX = 99998
PEAK = 78735
ROOT = 316
BITS = 40
LANE = (1 << BITS) - 1


def values(lo, hi):
    packed = 0
    for q in range(1, ROOT + 1):
        first = max(1, (lo + q - 1) // q)
        last = hi // q
        for d in range(first, last + 1):
            packed += prod(map(int, str(d))) << (BITS * (q * d - lo))
        top = max(ROOT + 1, first)
        if top <= last:
            wheel = ((1 << (BITS * q * (last - top + 1))) - 1) // ((1 << (BITS * q)) - 1)
            packed += (prod(map(int, str(q))) * wheel) << (BITS * (q * top - lo))
    length = hi - lo + 1
    mask = ((1 << (BITS * length)) - 1) // LANE
    assert (packed + ((1 << 39) - PEAK) * mask) & (mask << 39) == 0
    return [(packed >> (BITS * j)) & LANE for j in range(length)]


t = perf_counter()
scores = values(1, 316)
windows = 1
for lo in range(317, PEAK_INDEX, 256):
    scores.extend(values(lo, min(lo + 255, PEAK_INDEX - 1)))
    windows += 1
scores.append(PEAK)
digest = hashlib.sha256(b''.join(v.to_bytes(4, 'little') for v in scores)).hexdigest()
assert len(scores) == PEAK_INDEX and windows == 391
assert digest == 'c9b41906581f543f707b182f08b7621381a9788e22456a50b3c1df1d4d4c6d9d'
print(json.dumps({'windows': windows, 'verifiedPredecessors': PEAK_INDEX - 1,
                 'maximizerBeforeTarget': scores.index(max(scores[:-1])) + 1,
                 'maximumBeforeTarget': max(scores[:-1]), 'targetValue': scores[-1],
                 'positiveScoresSHA256_le_u32': digest,
                 'seconds': round(perf_counter()-t, 3)}, indent=2))
