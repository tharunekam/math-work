"""Stage a generated proof together with its exact canonical theorem prerequisites."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

worker, canonical, packet, manifest = (Path(arg).resolve() for arg in sys.argv[1:])
spec = json.loads(manifest.read_bytes())
lane = os.environ["LANE"]
def git(*args):
    return subprocess.check_output(["git", "-C", str(canonical), *args]).decode().strip()

if lane != spec["lane"] or git("rev-parse", "HEAD") != spec["base"]:
    raise ValueError("wrong stock group or canonical revision")
for row in spec["inputs"]:
    if git("rev-parse", "HEAD:" + row["path"]) != row["sha"]:
        raise ValueError("a canonical checker or prerequisite changed")
paths = {row["path"] for row in spec["files"]}
if len(paths) != len(spec["files"]) or not set(spec["check"]) <= paths:
    raise ValueError("invalid file manifest")
checksums = []
for row in spec["files"]:
    path = row["path"]
    source = worker / row["source"] if row["source"] else Path("generated") / path
    raw = source.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    blob = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
    if len(raw) != row["bytes"] or len(raw) > 524288 or digest != row["sha256"] or blob != row["blob"]:
        raise ValueError("source identity differs for " + path)
    if (canonical / path).exists():
        raise ValueError("canonical path already occupied: " + path)
    for directory in (packet / "files", canonical):
        target = directory / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
    checksums.append(digest + "  " + path)
for path in sorted(paths):
    command = [sys.executable, "-I", "-X", "utf8", "tools/lint.py", path, "data/catalog.json"]
    result = subprocess.run(command, cwd=canonical, capture_output=True)
    (packet / (Path(path).stem + "-lint.json")).write_bytes(result.stdout)
    verdict = json.loads(result.stdout)
    if result.returncode or verdict.get("ok") is not True or verdict.get("file") != path:
        raise ValueError("canonical lint rejected " + path)
(packet / "sha256.txt").write_text("\n".join(checksums) + "\n")
(packet / (lane + ".txt")).write_text("\n".join(spec["check"]) + "\n")
print("W402_GENERATED_CASE", lane, spec["base"], checksums, flush=True)
