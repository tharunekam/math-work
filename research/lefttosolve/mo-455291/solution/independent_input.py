"""Translate the immutable certificate for the independent C++ rules audit."""
from pathlib import Path
import hashlib
import json

base = Path(__file__).parent
raw = (base / "certificate.json").read_bytes()
assert hashlib.sha256(raw).hexdigest() == "5ec9e9a17b5bd5f454a1abbc7688c777dad6976ce03e9f8682e89d3156a293a4"
data = json.loads(raw)
assert data["board"] == [41, 12] and data["initial_turn"] == "Black"
rows = [([v], 0) for v in data["opening"]]
for item in data["entry"] + data["cycle"]:
    value = int(item["placement_mask"], 16)
    points = [v for v in range(492) if (value >> v) & 1]
    assert value >> 492 == 0 and len(points) == item["placed"]
    rows.append((points, item["captured"]))
print(len(rows), data["prefix_moves"])
for points, captures in rows:
    print(len(points), captures, *points)
