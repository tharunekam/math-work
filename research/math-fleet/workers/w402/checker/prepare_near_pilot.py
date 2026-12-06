"""Verify all quota-minimal distance-two through four sources and select the deepest checker case."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

worker, canonical, packet = (Path(s).resolve() for s in sys.argv[1:])
records = json.loads((worker / "checker/near-geometric-files.json").read_bytes())["files"]
if len(records) != 31 or len({r["path"] for r in records}) != 31:
    raise ValueError("candidate must have 31 distinct sources")
for row in records:
    path = row["path"]
    src = packet / "files" / path
    raw = src.read_bytes()
    if len(raw) != row["bytes"] or hashlib.sha256(raw).hexdigest() != row["sha256"]:
        raise ValueError("regenerated source differs from the original " + path)
    target = canonical / path
    if target.exists():
        raise ValueError("candidate would overwrite a registered file " + path)
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, target)
for row in records:
    path = row["path"]
    check = subprocess.run([sys.executable, "-I", "-X", "utf8", "tools/lint.py", path, "data/catalog.json"],
                           cwd=canonical, capture_output=True, check=True)
    lint = json.loads(check.stdout)
    if lint.get("ok") is not True or lint.get("file") != path:
        raise ValueError("official preflight rejected " + path)
    (packet / (Path(path).stem + "-lint.json")).write_bytes(check.stdout)
(packet / "sha256.txt").write_text("".join(row["sha256"] + "  " + row["path"] + "\n" for row in records))
leaves = [r for r in records if r["kind"] == "proof"]
if len(leaves) != 17 or max(r["rows"] for r in leaves) != 920:
    raise ValueError("short-distance finite partition sizes changed")
largest = max(leaves, key=lambda r:r["rows"])
section = [r for r in records if r["distance"] == largest["distance"]]
root = min((r for r in section if r["kind"] == "reduction"), key=lambda r:len(r["path"]))
if largest["distance"] != 4:
    raise ValueError("largest guarded subcase belongs to a different distance")
(packet / "near.txt").write_text(root["path"] + "\n" + largest["path"] + "\n")
print("W402_NEAR_STOCK_INPUT", root["path"], largest["path"], largest["rows"], largest["extensions"])
