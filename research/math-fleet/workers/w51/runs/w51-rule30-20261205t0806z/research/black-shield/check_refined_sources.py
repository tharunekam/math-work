"""Verify the exact generated finite certificates before passing them to Lean."""
from hashlib import sha256
import json
from pathlib import Path
import sys

manifest_path, directory, stats_path = map(Path, sys.argv[1:])
manifest = json.loads(manifest_path.read_bytes())
generator = manifest_path.with_name("make_refined_banks.mjs")
assert sha256(generator.read_bytes()).hexdigest() == manifest["generator_sha256"]
assert json.loads(stats_path.read_bytes()) == manifest["stats"]
assert len(manifest["targets"]) == 51
for target in manifest["targets"]:
    source = (directory / (target["module"] + ".lean")).read_bytes()
    assert len(source) == target["bytes"]
    assert sha256(source).hexdigest() == target["sha256"], target["module"]
assert [t["module"] for t in manifest["targets"]] == [
    r["module"] for r in manifest["stats"]
] + ["W51RefinedComplete"]
print("Matched all 50 generated families and their final combination.")
