"""Verify all successive first cyclic observer changes from complete finite physical orbits."""
from hashlib import sha256
import json
from pathlib import Path

here = Path(__file__).resolve().parent
source = here / "Rule30WesternOnset.lean"
if not source.exists():
    source = here.parent / "w51-rule30-20261205t0202z/lean" / source.name
last = 2048
mask = (1 << (last + 1)) - 1
rows = []
index = {}
x = 1
while x not in index:
    index[x] = len(rows)
    rows.append(x)
    x = ((x << 2) ^ ((x << 1) | x)) & mask
edge_start = index[x]
edge_period = len(rows) - edge_start
limit = len(rows) + edge_period
def row(t):
    return rows[t] if t < edge_start else rows[edge_start + (t - edge_start) % edge_period]

# Import one more age bit at every step. Computing the first repeated full
# word, rather than only taking its least period, identifies the exact
# first cyclic observer.
words = [0] * limit
last_onset, last_period = 0, 1
largest_moves = {}
plateaus = []
changes = 0
explicit_tests = 0
new_readings = 0
for age in range(last+1):
    seen = {}
    for d in range(limit):
        words[d] |= ((row(d + age) >> age) & 1) << age
    for d, word in enumerate(words):
        if word in seen:
            onset, period = seen[word], d - seen[word]
            break
        seen[word]=d
    else:
        raise AssertionError("finite word did not repeat")
    assert onset >= last_onset
    assert onset - last_onset <= last_period - 1
    largest_moves[last_period] = max(largest_moves.get(last_period,0), onset - last_onset)
    changes += onset > last_onset
    if age:
        for distance in range(last_onset, limit - last_period):
            same = ((words[distance] ^ words[distance+last_period]) >> age) == 0
            assert same == (period == last_period and onset <= distance)
            new_readings += 1
        pair = last_onset + last_period - 1
        assert ((words[pair] ^ words[pair+last_period]) >> age != 0) == (period == 2*last_period)
        explicit_tests += 1
    if period != last_period:
        assert period == 2 * last_period and onset == last_onset
        plateaus.append([age, last_period, period, onset])
    last_onset, last_period = onset, period
print(json.dumps({"source_sha256": sha256(source.read_bytes()).hexdigest(),
    "ages":last+1, "tested_observers":limit, "direct_arrival_readings":limit*(last+1),
    "width":last+1, "row_transient":edge_start,"row_period":edge_period,
    "onset_changes":changes,"new_age_comparisons":new_readings,"two_cell_doubling_tests":explicit_tests,"largest_observed_increment_by_period":largest_moves,
    "doubling_events_age_old_new_onset":plateaus,"last_onset":last_onset},indent=2))
