"""Bind each four-case stock check to the worker or to its checked fork."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

root = Path.cwd()
worker = root / "evidence" / os.environ["WORKER"] / "partition"
variant = worker.parent / "diagnostics" / "original-packet-replay" / "scalar-stock"
record = json.loads((variant / "remaining-verification.json").read_text())
problem = os.environ["TARGET"]
role = os.environ["ROLE"]
base = record["base"]
head = record["head"]
assert record["problem"] == problem and re.fullmatch(r"[0-9a-f]{40}", base)
assert head is None or re.fullmatch(r"[0-9a-f]{40}", head)
assert role in ("H1", "H3", "H4") and head is None
reduction = f"reductions/{problem}.R1.lean"
proofs = {f"proofs/{problem}.R1.H{i}.lean" for i in range(1, 5)}
paths = sorted({reduction} | proofs)
assert sorted(record["files"]) == paths
if os.environ["PHASE"] == "select":
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        print("base=" + base, file=out)
        print("head=" + (head or ""), file=out)
else:
    def git(repo, *args):
        return subprocess.check_output(["git", "-C", str(root / repo), *args], text=True).strip()
    assert git("canonical", "rev-parse", "HEAD") == base
    parent = problem.rsplit(".", 1)[0]
    assert git("canonical", "rev-parse", f"HEAD:reductions/{parent}.lean") == os.environ["PARENT_BLOB"]
    assert not git("canonical", "ls-tree", "-r", "HEAD", "--", f"proofs/{problem}.lean", *paths)
    if head:
        assert git("fork", "rev-parse", "HEAD") == head
        assert git("fork", "show", "-s", "--format=%P", "HEAD") == base
        assert set(git("fork", "diff", "--no-renames", "--name-status", base, head).splitlines()) == {"A\t" + p for p in paths}
    for path in paths:
        candidate = path in record["candidate_paths"]
        actual = root / "evidence" / record["candidate_paths"][path] if candidate else worker / path
        data = actual.read_bytes()
        if candidate:
            assert git("evidence", "rev-parse", "HEAD:" + record["candidate_paths"][path]) == record["files"][path]["git_blob"]
        metadata = record["files"][path]
        assert 0 < len(data) == metadata["bytes"] <= 524288
        assert hashlib.sha256(data).hexdigest() == metadata["sha256"]
        oid = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        assert oid == metadata["git_blob"]
        if head:
            assert (root / "fork" / path).read_bytes() == data
        target_path = root / "canonical" / path
        target_path.parent.mkdir(exist_ok=True)
        target_path.write_bytes(data)
    parent_module = "OMA.R_" + parent.replace(".", "_")
    split_module = "OMA.R_" + (problem + ".R1").replace(".", "_")
    item = reduction if role == "reduction" else f"proofs/{problem}.R1.{role}.lean"
    expected = (parent_module + "." + problem.rsplit(".",1)[1]) if role == "reduction" else (split_module + "." + role)
    theorem = split_module + ".main" if role == "reduction" else "OMA.solution"
    result = root / "result"
    result.mkdir(exist_ok=True)
    (result / "input.json").write_text(json.dumps({"file": item, "target": expected, "theorem": theorem, "role": role, "worker_commit": os.environ["GITHUB_SHA"], "canonical_base": base, "fork_head": head, "candidate_source": record["candidate_paths"][item], **record["files"][item]}, indent=2) + "\n")
    with open(os.environ["GITHUB_ENV"], "a") as out:
        print("ITEM=" + item, file=out)
        print("EXPECTED=" + expected, file=out)
        print("THEOREM=" + theorem, file=out)
        print("KIND=" + ("reduction" if role == "reduction" else "step"), file=out)
