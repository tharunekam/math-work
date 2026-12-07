"""Stage three disjoint registered reductions against their original signed parent."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

worker, canonical, packet = (Path(s).resolve() for s in sys.argv[1:])
plan = json.loads((worker / "checker/typed-degree-reductions.json").read_bytes())

def git(*arguments):
    return subprocess.check_output(["git", "-C", str(canonical), *arguments], text=True).strip()

if git("rev-parse", "HEAD") != plan["canonical"]:
    raise ValueError("unexpected canonical revision")
for item in plan["canonical_inputs"]:
    if git("rev-parse", "HEAD:" + item["path"]) != item["blob"]:
        raise ValueError("prerequisite or checker changed")
chosen = plan["files"]
if [x["distance"] for x in chosen] != [2, 3, 4]:
    raise ValueError("unexpected short-distance reductions")
members = plan["prior_signed"] + chosen
if len({x["path"] for x in members}) != len(members):
    raise ValueError("a signed file was replaced")
checksums = []
for member in members:
    path = member["path"]
    raw = (worker / member["source"]).read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != member["sha256"] or len(raw) != member["bytes"] or len(raw) > 524288:
        raise ValueError("source mismatch for " + path)
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + bytes([0]) + raw).hexdigest()
    if member.get("blob", blob) != blob:
        raise ValueError("Git blob mismatch for " + path)
    if (canonical / path).exists():
        raise ValueError("canonical path occupied at pinned base: " + path)
    for destination in (canonical / path, packet / "files" / path):
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(raw)
    checksums.append(digest + "  " + path)
for member in chosen:
    name = member["path"]
    lint = subprocess.run([sys.executable, "-I", "-X", "utf8", "tools/lint.py", name, "data/catalog.json"],
                          cwd=canonical, capture_output=True)
    (packet / (Path(name).stem + "-lint.json")).write_bytes(lint.stdout)
    verdict = json.loads(lint.stdout)
    if lint.returncode != 0 or verdict.get("ok") is not True or verdict.get("file") != name:
        raise ValueError("canonical lint rejected " + name)
(packet / "sha256.txt").write_text("\n".join(checksums) + "\n")
(packet / "short.txt").write_text("\n".join(r["path"] for r in chosen) + "\n")
