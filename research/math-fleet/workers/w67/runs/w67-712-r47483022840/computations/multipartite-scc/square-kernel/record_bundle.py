"""Pin the successful square-kernel compilation chain to the immutable worker sources."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
base = root.parent
commit = "d1cdef6db74ee4a15b371cc152f3a238a8758c93"
target = "research/math-fleet/workers/w67/runs/w67-712-r47483022840/FleetHelpers/"
git = ["git", "--git-dir=" + str(base / "workstore.git")]
listing = subprocess.check_output(git + ["ls-tree", "-r", commit + ":" + target], text=True)
registered = {}
for line in listing.splitlines():
    metadata, path = line.split("\t")
    registered[path] = metadata.split()[2]
names = ["SquarePolar", "SquareCell"] + ["SquareChart%02d" % i for i in range(36)]
names += ["SquareCoverage", "SquareBlockBound", "SquareClip", "SquareRectangle"]
journals = [
    "whole-build.jsonl",
    "SquareClip-build.jsonl",
    "SquareChart19-SquareBlockBound-SquareRectangle-build.jsonl",
    "SquareRectangle-build.jsonl",
]
latest = {}
recovered = []
for name in journals:
    for line in (root / name).read_text().splitlines():
        row = json.loads(line)
        if row["exit_status"]:
            recovered.append(row)
        else:
            latest[row["module"]] = row
records = []
for name in names:
    module = "FleetHelpers." + name
    row = latest[module]
    path = root / "src" / "FleetHelpers" / (name + ".lean")
    data = path.read_bytes()
    sha = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    assert sha == registered[name + ".lean"], name
    assert hashlib.sha256(data).hexdigest() == row["source_sha256"], name
    assert not re.search(rb"\b(sorry|admit|native_decide)\b|^\s*axiom\s", data, re.MULTILINE), name
    assert row["exit_status"] == 0 and not row["stderr"], name
    assert "axioms" in row["stdout"] and not any(x in row["stdout"] for x in ["sorryAx", "warning:", "error:"]), name
    olean = root / "oleans" / "FleetHelpers" / (name + ".olean")
    with olean.open("rb") as stream:
        assert stream.read(5) == b"olean", name
    records.append({**row, "target_path": target + name + ".lean", "source_git_blob": sha})
assert len(records) == 42
version = subprocess.check_output([sys.executable, str(base / "pinned-lean/lean.py"), "--version"], text=True).strip()
receipt = {
    "source_commit": commit,
    "upstream_base": "b4eeacb116ff0a966ecaf63ffd6bd90a6a7d5bb1",
    "lean": version,
    "official_release_shared_library": json.loads((base / "pinned-lean/shared.json").read_text()),
    "status": "KERNEL_VERIFIED_HELPERS",
    "theorem": "FleetHelpers.SquarePolar.rectangle",
    "quantifiers": "Every integer threshold t and four nonnegative integer masses a,b,c,d.",
    "module_count": 42,
    "final_exit_status": 0,
    "completed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "environment": {"LEAN_MIN_IMPORTS": "Init.Omega,Init.Data.Int.Lemmas,Init.Data.List.Basic", "LEAN_PATH": str(root / "oleans")},
    "modules": records,
    "recovery": "One earlier cache write produced a zero-byte SquareChart19.olean while the workspace was full. Its source was recompiled, then the aggregate and final theorem were compiled successfully. Every source hash and current output header is verified here.",
    "root_theorem_status": "OPEN",
}
(root / "kernel-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
(root / "recovered-attempts.json").write_text(json.dumps(recovered, indent=2) + "\n")
print(json.dumps({"modules": 42, "source_commit": commit, "final_exit_status": 0, "final_stdout": records[-1]["stdout"]}))
