"""Enumerate sorted multiplicities in the 13-site, seven-distance, two-rare case."""
import json
from pathlib import Path
import sys

def common_part(total, minimum, slots):
    if slots == 0:
        if total == 0:
            yield []
        return
    for value in range(minimum, total // slots + 1):
        for tail in common_part(total-value, value, slots-1):
            yield [value, *tail]

rows = [[a, b, *rest] for a in range(1,14) for b in range(a,14)
        for rest in common_part(78-a-b,14,5)]
assert len(rows) == 46 and len(set(map(tuple,rows))) == 46
assert all(sum(row)==78 and row[1]+row[0]<=8 and row[0]<=4 for row in rows)
Path(sys.argv[1]).write_text(json.dumps(rows, separators=(",",":"))+"\n")
