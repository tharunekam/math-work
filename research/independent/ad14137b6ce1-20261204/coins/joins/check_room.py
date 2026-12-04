"""Independent finite regression for the full-unit room inequality.

The mathematical proof is in ROOM_IMPROVEMENT.md. This finite check does not
replace it and is not a Lean/root checker.
"""
import hashlib
import json
from pathlib import Path
from datetime import datetime, timezone

tested = 0
for u in range(1, 1 << 12):
    l = u.bit_length()
    q = l - u.bit_count()
    for start in range(l):
        inside = {(start + j) % l for j in range(q)}
        outside = [j for j in range(l) if j not in inside]
        positive = sum(1 << j for j in inside if (u >> j) & 1)
        negative = sum(1 << j for j in outside if not ((u >> j) & 1))
        for j in outside:
            if j == 0 or j - 1 in inside:
                negative += 1 << j
            if j == l - 1 or j + 1 in inside:
                positive += 1 << (j + 1)
        assert positive - negative == u, (u, start)
        assert negative <= u, (u, start, negative)
        assert positive <= 2 * u, (u, start, positive)
        tested += 1

root = Path(__file__).resolve().parent
receipt = {
    "checked_at": datetime.now(timezone.utc).isoformat(),
    "kind": "independent finite regression, not Lean",
    "values": (1 << 12) - 1,
    "cyclic_intervals": tested,
    "exit_code": 0,
    "sources": {
        name: hashlib.sha256((root / name).read_bytes()).hexdigest()
        for name in ["check_room.py", "ROOM_IMPROVEMENT.md"]
    },
    "scope": "N<=u for all cyclic intervals through 12 bits; full root unresolved",
}
(root / "room-replay.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, indent=2))
