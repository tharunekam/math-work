"""Build one immutable candidate commit containing only the theorem and its signed imports."""
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

worker, canonical, packet = (Path(value).resolve() for value in sys.argv[1:])
plan = json.loads((worker / "checker/four-clean-graphs.json").read_bytes())
distance = int(os.environ["DISTANCE"])
target, = (entry for entry in plan["targets"] if entry["distance"] == distance)
inputs = {entry["path"]: entry for entry in plan["prior_signed_reductions"]}
required = [inputs[path] for path in target["prerequisites"]] + [target]
packet.mkdir(parents=True, exist_ok=True)
(packet / "files/proofs").mkdir(parents=True, exist_ok=True)
(packet / "files/reductions").mkdir(parents=True, exist_ok=True)


def git(*args, input_bytes=None, env=None):
    return subprocess.check_output(["git", "-C", str(canonical), *args], input=input_bytes, env=env)


def oid(expression):
    return git("rev-parse", "--verify", expression).decode().strip()


base = plan["base"]
if oid("HEAD") != base or git("status", "--porcelain"):
    raise ValueError("work tree does not match the immutable canonical base")
for row in plan["canonical_inputs"]:
    if oid(base + ":" + row["path"]) != row["blob"]:
        raise ValueError("canonical input changed: " + row["path"])

added = []
for row in required:
    path = row["path"]
    raw = (worker / row["source"]).read_bytes()
    if (len(raw) != row["bytes"] or hashlib.sha256(raw).hexdigest() != row["sha256"]
            or git("hash-object", "--stdin", input_bytes=raw).decode().strip() != row["blob"]):
        raise ValueError("original source differs: " + path)
    copy = packet / "files" / path
    copy.write_bytes(raw)
    if git("ls-tree", base, "--", path):
        if oid(base + ":" + path) != row["blob"] or row is target:
            raise ValueError("canonical target or prerequisite changed: " + path)
        continue
    (canonical / path).write_bytes(raw)
    added.append(path)

git("add", "--", *added)
tree = git("write-tree").decode().strip()
identity = dict(os.environ)
for role in ("AUTHOR", "COMMITTER"):
    identity[f"GIT_{role}_NAME"] = "Math fleet W402"
    identity[f"GIT_{role}_EMAIL"] = "math-fleet-w402@users.noreply.github.com"
    identity[f"GIT_{role}_DATE"] = plan["timestamp"]
message = f"Erdos64: complete the distance-{distance} registered graph theorem"
head = git("commit-tree", tree, "-p", base, "-m", message, env=identity).decode().strip()
git("checkout", "-q", "--detach", head)
if oid("HEAD^") != base or oid("HEAD^{tree}") != tree or git("status", "--porcelain"):
    raise ValueError("clean commit or parent differs")
changes = git("diff-tree", "-r", "--no-commit-id", "--name-status", base, head).decode().splitlines()
if sorted(changes) != sorted("A\t" + path for path in added):
    raise ValueError("unexpected change in the staged candidate")
for row in required:
    if oid(head + ":" + row["path"]) != row["blob"]:
        raise ValueError("committed source object differs: " + row["path"])
lint = subprocess.run([sys.executable, "-I", "-X", "utf8", "tools/lint.py", target["path"], "data/catalog.json"],
                      cwd=canonical, capture_output=True)
(packet / "target-lint.json").write_bytes(lint.stdout)
lint_record = json.loads(lint.stdout)
if lint.returncode or lint_record["ok"] is not True or lint_record["file"] != target["path"]:
    raise ValueError("canonical linter rejected the exact statement")
pack = git("pack-objects", "--stdout", "--revs", input_bytes=(head + "\n^" + base + "\n").encode())
(packet / "objects.pack").write_bytes(pack)
receipt = {"base": base, "head": head, "tree": tree, "target": target, "added": added,
           "checked_inputs": required, "raw_commit_base64": base64.b64encode(git("cat-file", "commit", head)).decode(),
           "pack_sha256": hashlib.sha256(pack).hexdigest(), "pack_bytes": len(pack)}
(packet / "clean-tree.json").write_text(json.dumps(receipt, indent=2) + "\n")
(packet / "sha256.txt").write_text("".join(row["sha256"] + "  " + row["path"] + "\n" for row in required))
(packet / "candidate.txt").write_text(target["path"] + "\n")
with Path(os.environ["GITHUB_ENV"]).open("a") as environment:
    environment.write("CANONICAL=" + head + "\n")
print("W402_CLEAN_RESIDUAL_TREE " + json.dumps(receipt), flush=True)
