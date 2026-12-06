"""Capture the canonical lint output for each exact registered source and signed parent."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys


def main(worker, canonical, candidates, result):
    parents = json.loads((worker / "checker/reversed-six-clean.json").read_bytes())["prior_signed_reductions"]
    sources = json.loads((worker / "checker/reduced-near-manifest.json").read_bytes())
    for parent in parents:
        raw = (worker / parent["source"]).read_bytes()
        dest = canonical / parent["path"]
        if sha256(raw).hexdigest() != parent["sha256"] or dest.exists() and dest.read_bytes() != raw:
            raise ValueError("signed prerequisite differs")
        dest.write_bytes(raw)
    accepted = []
    for row in sources:
        raw = (candidates / row["path"]).read_bytes()
        if sha256(raw).hexdigest() != row["sha256"]:
            raise ValueError("generated candidate differs from its manifest")
        (canonical / row["path"]).write_bytes(raw)
        cmd = [sys.executable, "-I", "-X", "utf8", "tools/lint.py", row["path"], "data/catalog.json"]
        proc = subprocess.run(cmd, cwd=canonical, capture_output=True)
        base = result / f"distance-{row['distance']}"
        base.with_suffix(".stdout").write_bytes(proc.stdout)
        base.with_suffix(".stderr").write_bytes(proc.stderr)
        data = json.loads(proc.stdout)
        valid = proc.returncode == 0 and data["file"] == row["path"] and data["ok"] is True
        record = {"canonical":os.environ["UPSTREAM_BASE"], "source":row, "command":cmd,
                  "exit":proc.returncode, "lint":data, "lint_clean":valid}
        base.with_suffix(".json").write_text(json.dumps(record, indent=2)+"\n")
        print("W402_REGISTERED_SOURCE_LINT " + json.dumps(record), flush=True)
        accepted.append(valid)
    return 0 if all(accepted) else 1


if __name__ == "__main__":
    raise SystemExit(main(*(Path(p).resolve() for p in sys.argv[1:])))
