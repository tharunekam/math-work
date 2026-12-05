"""Compute each western record orbit and compare it with independent diagonal returns."""
from hashlib import sha256
import json
from pathlib import Path

d = Path(__file__).resolve().parent
source = d / "Rule30WesternOrbit.lean"
if not source.is_file():
    source = d.parent / "w51-rule30-20261205t0202z/lean" / source.name
last_age = 512
mask = (1 << (last_age + 1)) - 1
seen = {}
rows = []
row = 1
while row not in seen:
    seen[row] = len(rows)
    rows.append(row)
    row = ((row << 2) ^ ((row << 1) | row)) & mask
row_onset = seen[row]
row_period = len(rows) - row_onset
max_gap = 128
last_d = row_onset + 2 * row_period

# Physical signed-coordinate rows computed from the untruncated full-line
# evolution. The observer word collects bit -d at ages 0 through last_age.
origin = last_d + last_age + 2
bits = 1 << origin
records = [0] * (last_d + 1)
for t in range(last_d + last_age + 1):
    for distance in range(max(0, t - last_age), min(t, last_d) + 1):
        age = t - distance
        records[distance] |= ((bits >> (origin - distance)) & 1) << age
    bits = (bits << 1) ^ (bits | (bits >> 1))

def state(time):
    if time < row_onset:
        return rows[time]
    return rows[row_onset + (time - row_onset) % row_period]

# First unreachable diagonal through last_age for every tested spacing.
cutoffs = {}
for p in range(1, max_gap + 1):
    diffs = [row ^ state(t + p) for t, row in enumerate(rows)]
    cutoffs[p] = max((v & -v).bit_length() - 1 if v else last_age + 1 for v in diffs)

periods = []
onsets = []
checks = 0
for age in range(last_age + 1):
    m = (1 << (age + 1)) - 1
    words = [w & m for w in records]
    first_seen = {}
    for j, word in enumerate(words):
        if word in first_seen:
            onset = first_seen[word]
            period = j - onset
            break
        first_seen[word] = j
    else:
        raise AssertionError("expected a complete period within the independently exhausted row orbit")
    def representative(n):
        return n if n < onset else onset + (n - onset) % period
    assert len(set(words)) == onset + period
    assert all(first_seen[x] == representative(n) for n, x in enumerate(words))
    assert age * (period - 1) >= onset and (1 << age) % period == 0
    for p in range(1, max_gap + 1):
        assert (p % period == 0) == (age < cutoffs[p])
        checks += 1
    if periods:
        old = periods[-1]
        assert period in (old, 2 * old)
        assert (period == 2 * old) == (age == cutoffs[old])
    periods.append(period)
    onsets.append(onset)

print(json.dumps({
    "source_sha256": sha256(source.read_bytes()).hexdigest(),
    "tested_depths": len(periods),
    "tested_observers_per_depth": len(records),
    "complete_canonical_record_comparisons": len(periods) * len(records),
    "divisibility_cutoff_comparisons": checks,
    "maximum_transient": max(onsets),
    "doubling_ages": [i for i in range(1, len(periods)) if periods[i] > periods[i - 1]],
    "sample_orbits": {str(i): {"transient": onsets[i], "period": periods[i]}
        for i in [0, 2, 3, 7, 8, 28, 29, 398, 399, 400, 512]},
}, indent=2))
