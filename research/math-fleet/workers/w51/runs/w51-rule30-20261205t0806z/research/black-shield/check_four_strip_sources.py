"""Verify the exact generated finite certificates before passing them to Lean."""
from hashlib import sha256
import json
from pathlib import Path
import sys

manifest_path, directory, stats_path = map(Path, sys.argv[1:])
manifest = json.loads(manifest_path.read_bytes())
generator = manifest_path.with_name("make_four_strips.mjs")
assert sha256(generator.read_bytes()).hexdigest() == manifest["generator_sha256"]
assert json.loads(stats_path.read_bytes()) == manifest["stats"]
assert len(manifest["targets"]) == 81
for target in manifest["targets"] + manifest["physical_prerequisites"]:
    source = (directory / (target["module"] + ".lean")).read_bytes()
    assert len(source) == target["bytes"], (target["module"], len(source), target["bytes"])
    assert sha256(source).hexdigest() == target["sha256"], target["module"]
assert manifest["targets"][0]["module"] == "W51FourWidth6Rows"
assert manifest["targets"][-1]["module"] == "W51FourStripComplete"
print("Matched all finite strip sources and their exact generating program.")
