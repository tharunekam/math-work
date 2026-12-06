"""Replay the marked-shell candidate, contrasting the two extreme verified row counts."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

worker, canonical, packet = (Path(s).resolve() for s in sys.argv[1:])
records = json.loads((worker / "checker/shell-geometric-files.json").read_bytes())["files"]
if len(records) != 10 or len({r["path"] for r in records}) != 10:
    raise ValueError("candidate must have ten distinct sources")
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
if sorted(r["rows"] for r in leaves) != [323,449,600,765,831,856]:
    raise ValueError("checked subcase sizes changed")
for label, row in [("smallest",min(leaves, key=lambda r:r["rows"])),
                   ("largest",max(leaves, key=lambda r:r["rows"]))]:
    (packet / (label + ".txt")).write_text(row["path"] + "\n")
    print("W402_MARKED_SHELL_INPUT", label, row["path"], row["rows"], row["extensions"], row["sha256"])
