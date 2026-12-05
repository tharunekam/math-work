"""Check the exact common-driver witness using explicit western columns."""
from pathlib import Path
import json
import sys

WORD = 6493990551551
LENGTH = 110
SEEDS = (0, 64755)
folder = Path(sys.argv[2])
assert sys.argv[1] == "--verify"
source = (folder / "W51CommonDriverWitness.lean").read_text()
assert "def word : Nat := 6493990551551" in source
assert "if b then 64755 else 0" in source
states = []
western = []
for seed in SEEDS:
    rows = [seed]
    for t in range(LENGTH):
        current = rows[-1]
        center = (WORD >> t) & 1
        rows.append(((current << 1) | center) ^ (current | (current >> 1)))
    states.append(rows)
    columns = [[(WORD >> t) & 1 for t in range(LENGTH + 1)]]
    columns.append([columns[0][t+1] ^ (columns[0][t] | (rows[t] & 1))
                    for t in range(LENGTH)])
    for n in range(2, 32):
        columns.append([columns[n-1][t+1] ^ (columns[n-1][t] | columns[n-2][t])
                        for t in range(LENGTH + 1 - n)])
    western.append(columns)

def cell(b, t, c):
    return western[b][-c][t] if c <= 0 else (states[b][t] >> (c - 1)) & 1

checked = 0
for b in range(2):
    for t in range(61):
        for c in range(-30, 31):
            assert cell(b, t+1, c) == (cell(b, t, c-1) ^ (cell(b, t, c) | cell(b, t, c+1)))
            checked += 1
assert all(cell(b, t, 0) == 1 for b in range(2) for t in range(35))
assert all(cell(0, t, 0) == cell(1, t, 0) for t in range(81))
assert cell(0, 35, 0) == cell(1, 35, 0) == 0
assert all(cell(0, t, 1) == cell(1, t, 1) for t in range(35, 51))
assert cell(0, 51, 1) == 0 and cell(1, 51, 1) == 1
print(json.dumps({"driver": str(WORD), "initial_eastern_words": [str(s) for s in SEEDS],
                  "black_ticks": 35, "white_endpoint": 35,
                  "first_east_difference_after_endpoint": 16,
                  "east_at_51": [0, 1], "locally_checked_updates": checked,
                  "checked_columns": [-30, 30], "checked_ages": [0, 60],
                  "common_driver_checked_through": 80,
                  "scope": "General two-sided initial data with a prescribed common driver for all time. Western support is unrestricted.",
                  "kernel_verified": False, "root_proved": False}, sort_keys=True))
