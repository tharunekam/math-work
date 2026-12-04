"""Replay frozen finite-height tables, without rewriting any frozen input.

This is a root replay and source review, not a separate implementation of
the modular Catalan recurrence or of the large original searches.
"""
import hashlib
import importlib.util
import json
import sys
from pathlib import Path


directory = Path(__file__).resolve().parent.parent / "theory/finite-checkpoint"
sys.path.insert(0, str(directory))
from first_joint_wheel import profile
from finite_height_costs import frontier
from exact_small_candidate import count

for line in (directory / "SHA256SUMS").read_text().splitlines():
    digest, filename = line.split("  ", 1)
    assert Path(filename).name == filename
    assert hashlib.sha256((directory / filename).read_bytes()).hexdigest() == digest

first, _, _, _ = profile()
assert first == json.loads((directory / "first-joint-wheel.json").read_text())
expected_heights = json.loads((directory / "finite-height-costs.json").read_text())
heights = frontier([row["target_bits"] for row in expected_heights])
assert heights == expected_heights
original = {int(p): r for p, r in json.loads((directory / "weighted-joint-55.json").read_text()).items()}
pruned = json.loads((directory / "pruned-joint-heights.json").read_text())
for expected in pruned["rows"]:
    selected = {p: r for p, r in original.items() if p <= expected[1]}
    actual, _, _, _ = profile(selected, int(pruned["floor_N"]))
    assert [len(selected), max(selected), actual["bitlength_modulus"], actual["bitlength_n"],
            actual["surviving_pairs"], actual["surviving_distinct_rows"]] == expected
candidate = count(45630229389144916165)
assert candidate == json.loads((directory / "best-66bit-candidate.json").read_text())

receipt = {
    "status": "frozen_finite_tables_replayed",
    "manifest_sha256": hashlib.sha256((directory / "SHA256SUMS").read_bytes()).hexdigest(),
    "first_joint_rows": first["surviving_distinct_rows"],
    "first_joint_pairs": first["surviving_pairs"],
    "height_table_rows": len(heights), "pruning_rows": len(pruned["rows"]),
    "exact_66bit_target": candidate["n"], "exact_66bit_count": candidate["a(n)"],
    "original_large_searches_replayed": False,
    "independent_full_reimplementation": False,
    "lean_verified": False, "full_conjecture_proved": False,
    "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
}
output = Path(__file__).with_name("finite-theory-root-replay.json")
output.write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, indent=2))
