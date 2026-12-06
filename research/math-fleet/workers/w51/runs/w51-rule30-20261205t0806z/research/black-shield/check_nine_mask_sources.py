"""Bind the nine generated proof groups and their final combination before Lean runs."""
from hashlib import sha256
import json
from pathlib import Path
import sys

manifest_path, directory, stats_path = map(Path, sys.argv[1:])
manifest = json.loads(manifest_path.read_bytes())
generator = manifest_path.with_name("make_nine_masks.mjs")
assert sha256(generator.read_bytes()).hexdigest() == manifest["generator_sha256"]
stats = json.loads(stats_path.read_bytes())
assert stats == manifest["stats"] and len(stats) == 365
assert len({s["proof"] for s in stats}) == 365
assert sum(s["leaves"] for s in stats) == 2977621
assert all(s["pieces"] == s["joins"] + 1 for s in stats)
expected = [f"W51NineMaskStage{i}" for i in range(1, 10)] + ["W51NineMaskComplete"]
assert [t["module"] for t in manifest["targets"]] == expected
for t in manifest["targets"]:
    data = (directory / (t["module"] + ".lean")).read_bytes()
    assert len(data) == t["bytes"]
    assert sha256(data).hexdigest() == t["sha256"], t["module"]
print("All ten source digests and all 365 distinct finite pattern checks match.")
