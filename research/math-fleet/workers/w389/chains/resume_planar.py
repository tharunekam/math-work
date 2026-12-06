"""Restore the 28 source-identical accepted modules and compile the two anchored successors."""
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import shutil
import sys

mode = sys.argv[1]
stage, old, out, result = map(Path, sys.argv[2:])
terminal = ["AnchorParity", "SeventeenWitness"]
old_rows = json.loads((old / "integrated-receipt.json").read_bytes())["modules"]


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


if mode == "prepare":
    manifest = json.loads((stage / "manifest.json").read_bytes())
    base = manifest["modules"]
    assert len(base) == len(set(base)) == 28
    assert set(old_rows) == set(base) | {"AnchorParity"}
    assert not old_rows["AnchorParity"]["accepted"]
    for mod in base:
        row = old_rows[mod]
        source = stage / (mod.replace(".", "/") + ".lean")
        log = Path(mod + ".log")
        obj = Path(mod.replace(".", "/") + ".olean")
        assert row["accepted"] and row["exit"] == 0 and not row["errors"]
        assert mod in manifest["canonical_modules"] or not row["warnings"]
        assert all(set(a) <= {"propext", "Classical.choice", "Quot.sound"} for a in row["axioms"].values())
        assert digest(source) == row["source_sha256"]
        assert digest(old / log) == row["stdout_sha256"]
        assert (old / obj).stat().st_size > 0
        (out / obj).parent.mkdir(parents=True, exist_ok=True)
        for file in [log, obj]:
            shutil.copyfile(old / file, out / file)
    for mod in terminal:
        source = stage / (mod + ".lean")
        assert re.findall(r"(?m)^#print axioms [\w.]+$", source.read_text())
        manifest["generated"][mod] = digest(source)
    manifest["modules"] = base + terminal
    (result / "complete-staging.json").write_text(json.dumps(manifest, indent=2) + "\n")
    manifest["modules"] = terminal
    (stage / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
elif mode == "merge":
    path = out / "integrated-receipt.json"
    new = json.loads(path.read_bytes()) if path.is_file() else {"modules": {}}
    manifest = json.loads((result / "complete-staging.json").read_bytes())
    assert set(new["modules"]) <= set(terminal)
    combined = {**{m: old_rows[m] for m in manifest["modules"] if m not in terminal}, **new["modules"]}
    new["modules"] = combined
    new["all_accepted"] = set(combined) == set(manifest["modules"]) and all(row["accepted"] for row in combined.values())
    new["resumed_artifact"] = 15977622249
    new["source_commit"] = os.environ["GITHUB_SHA"]
    path.write_text(json.dumps(new, indent=2) + "\n")
else:
    raise ValueError(mode)
