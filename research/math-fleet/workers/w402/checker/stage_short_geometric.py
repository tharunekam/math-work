"""Reconstruct the short-distance alternatives against the pinned public theorem."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

worker, canonical, packet = (Path(arg).resolve() for arg in sys.argv[1:])
plan = json.loads((worker / "checker/short-geometric-package.json").read_bytes())
lane = os.environ["LANE"]
if lane not in plan["groups"]:
    raise ValueError("unregistered verification group")


def git(*args):
    return subprocess.check_output(["git", "-C", str(canonical), *args]).decode().strip()


def goal(path):
    stem = Path(path).stem
    return stem.removesuffix(".R1") if path.startswith("reductions/") else stem


if git("rev-parse", "HEAD") != plan["base"]["head"]:
    raise ValueError("unexpected canonical revision")
for entry in plan["base"]["inputs"]:
    if git("rev-parse", "HEAD:" + entry["path"]) != entry["sha"]:
        raise ValueError("canonical prerequisite or checker changed")

rows = plan["unchanged"] + plan["geometric"]
paths = {row["path"] for row in rows}
if len(rows) != plan["file_count"] or len(paths) != len(rows):
    raise ValueError("unexpected public-file count or duplicate path")
if paths.intersection(plan["removed_proofs"]):
    raise ValueError("a replaced monolithic proof remains in the candidate")
goals = {goal(path) for path in paths}
if len(goals) != len(paths):
    raise ValueError("two files discharge the same registered goal")
for row in plan["geometric"]:
    if row["kind"] == "reduction":
        stem = Path(row["path"]).stem
        if any(stem + suffix not in goals for suffix in (".H1", ".H2")):
            raise ValueError("incomplete binary partition: " + stem)
for old in plan["removed_proofs"]:
    if goal(old) not in goals:
        raise ValueError("replacement failed to address an original goal")

checksums = []
for row in rows:
    path = row["path"]
    source = worker / row["source"] if "source" in row else Path("generated") / path
    raw = source.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if len(raw) != row["bytes"] or len(raw) > 524288 or digest != row["sha256"]:
        raise ValueError("candidate size or SHA-256 mismatch: " + path)
    if "blob" in row:
        header = f"blob {len(raw)}\0".encode()
        if hashlib.sha1(header + raw).hexdigest() != row["blob"]:
            raise ValueError("immutable Git blob mismatch: " + path)
    if (canonical / path).exists():
        raise ValueError("canonical path already occupied: " + path)
    for target in (packet / "files" / path, canonical / path):
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
    checksums.append(digest + "  " + path)

for row in rows:
    path = row["path"]
    result = subprocess.run([sys.executable, "-I", "-X", "utf8", "tools/lint.py",
                             path, "data/catalog.json"], cwd=canonical, capture_output=True)
    (packet / (Path(path).stem + "-lint.json")).write_bytes(result.stdout)
    lint = json.loads(result.stdout)
    if result.returncode or lint.get("ok") is not True or lint.get("file") != path:
        raise ValueError("canonical lint rejected " + path + ": " +
                         result.stdout.decode("utf8", "replace")[-500:])
(packet / "sha256.txt").write_text("\n".join(checksums) + "\n")
(packet / (lane + ".txt")).write_text("\n".join(plan["groups"][lane]) + "\n")
print("W402_SHORT_GEOMETRIC_INPUT", lane, len(rows), plan["groups"][lane], flush=True)
