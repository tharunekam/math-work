"""Resume the four audited, source-identical predecessors of the corrected Apex module."""
from hashlib import sha256
from pathlib import Path
import json
import re
import shutil
import sys

old_names = ["E107Geometry", "ChainPoints", "JoinedOrientation", "FourOutcomes"]
new_names = ["AnchorParity", "SeventeenWitness"]
mode = sys.argv[1]
stage, old, out, result = [Path(arg) for arg in sys.argv[2:]]
digest = lambda path: sha256(path.read_bytes()).hexdigest()

if mode == "prepare":
    manifest = json.loads((stage / "manifest.json").read_bytes())
    previous = json.loads((old / "integrated-receipt.json").read_bytes())["modules"]
    assert manifest["modules"][:4] == old_names and len(manifest["modules"]) == 28
    assert not previous["Apex"]["accepted"]
    for name in old_names:
        row = previous[name]
        assert row["accepted"] and not row["warnings"] and not row["errors"] and row["exit"] == 0
        assert digest(old / (name + ".log")) == row["stdout_sha256"]
        assert digest(stage / (name + ".lean")) == manifest["generated"][name] == row["source_sha256"]
        assert (old / (name + ".olean")).stat().st_size > 0
        for ext in [".olean", ".log"]:
            shutil.copyfile(old / (name + ext), out / (name + ext))
    for name in new_names:
        src = stage / (name + ".lean")
        assert re.findall(r"(?m)^#print axioms [\w.]+$", src.read_text())
        manifest["generated"][name] = digest(src)
    manifest["modules"].extend(new_names)
    assert len(set(manifest["modules"])) == 30
    (result / "complete-staging.json").write_text(json.dumps(manifest, indent=2) + "\n")
    manifest["modules"] = manifest["modules"][4:]
    (stage / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
elif mode == "merge":
    old_result = json.loads((old / "integrated-receipt.json").read_bytes())["modules"]
    current_path = out / "integrated-receipt.json"
    current = json.loads(current_path.read_bytes()) if current_path.exists() else {"modules": {}}
    assert set(old_names).isdisjoint(current["modules"])
    combined = {**{name: old_result[name] for name in old_names}, **current["modules"]}
    current["modules"] = combined
    manifest = json.loads((result / "complete-staging.json").read_bytes())
    current["all_accepted"] = set(combined) == set(manifest["modules"]) and all(row["accepted"] for row in combined.values())
    current["resumed_artifact"] = 15959197044
    current["source_commit"] = __import__("os").environ["GITHUB_SHA"]
    current_path.write_text(json.dumps(current, indent=2) + "\n")
else:
    raise ValueError(mode)
