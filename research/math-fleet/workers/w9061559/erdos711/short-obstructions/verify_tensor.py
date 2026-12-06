"""Independently count all divisibility incidences of a stored finite certificate."""
import json
import sys

with open(sys.argv[1]) as source:
    case = json.load(source)
rows = case["D"]
assert len(set(rows)) == len(rows) and all(1 <= d <= case["n"] for d in rows)
offset, width = int(case["m"]), case["width"]
slots = [s for s in range(1, width + 1) if any((offset + s) % d == 0 for d in rows)]
assert slots == case["slots"] and len(slots) < len(rows)
print(f'n={case["n"]}, {len(rows)} rows, {len(slots)} slots, F_open >= {width + 2}')
