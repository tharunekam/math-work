"""Run the unmodified LeftToSolve linter and kernel checker on the pinned reduction chain."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

workspace = Path(os.environ["GITHUB_WORKSPACE"])
official = workspace / "official"
evidence = workspace / "evidence"
packet = Path(os.environ["PACKET"])
out = workspace / "results"
out.mkdir(exist_ok=True)
base = os.environ["UPSTREAM"]
source_commit = os.environ["GITHUB_SHA"]
root = "Erdos552.erdos_552.parts.ii"
parent_id = root + ".R2.H2.R1.H2.R1"
rid = parent_id + ".H2.R1"
parent = "reductions/" + parent_id + ".lean"
red = "reductions/" + rid + ".lean"
step = "proofs/" + rid + ".H1.lean"
ancestry = {"reductions/" + root + ".R2.lean": "2b0d589a492fdd303c507e10629ad5267f821192",
            "reductions/" + root + ".R2.H2.R1.lean": "5cc5aa4ecfdf57489083f9c259be8f9d20d4db21"}
pins = {"tools/check.sh": "86418813a1ec40ac6f59c89920c7201c5788af1a",
        "tools/lint.py": "1de1860775096b64aa201a05483e73a5b8309d61",
        "data/catalog.json": "a9ce8999fa8f93813d0477e74a15f82f63133996", **ancestry}
entries = [(parent, packet / "RegisteredReduction.lean", "W103 signed prerequisite"),
           (red, packet / "official" / red, "W68 reduction"),
           (step, packet / "official" / step, "W68 proof")]
report = {"accepted": False, "upstream_commit": base, "worker_commit": source_commit,
          "formal": os.environ["FORMAL"], "mathlib": os.environ["MATHLIB"], "lean_commit": os.environ["LEAN_COMMIT"],
          "run": os.environ["GITHUB_RUN_ID"], "attempt": os.environ["GITHUB_RUN_ATTEMPT"], "commands": [], "sources": {}}


def save():
    (out / "receipt.json").write_text(json.dumps(report, indent=2) + "\n")


def git(cwd, *args):
    return subprocess.check_output(["git", *args], cwd=cwd)


def record(label, cwd, argv):
    result = subprocess.run(argv, cwd=cwd, capture_output=True)
    for stream in ("stdout", "stderr"):
        (out / (label + "." + stream)).write_bytes(getattr(result, stream))
    report["commands"].append({"label": label, "cwd": str(cwd), "argv": argv,
                               "exit": result.returncode, "stdout": label + ".stdout", "stderr": label + ".stderr"})
    save()
    sys.stdout.buffer.write(result.stdout)
    sys.stderr.buffer.write(result.stderr)
    result.check_returncode()
    return result.stdout


def main():
    assert git(official, "rev-parse", "HEAD").decode().strip() == base
    assert git(evidence, "rev-parse", "HEAD").decode().strip() == source_commit
    report["lean_version"] = record("lean-version", workspace / "formal", ["lean", "--version"]).decode().strip()
    assert report["lean_commit"] in report["lean_version"]
    for path, blob in pins.items():
        assert git(official, "rev-parse", base + ":" + path).decode().strip() == blob
        assert git(official, "hash-object", path).decode().strip() == blob
    report["trusted_inputs"] = pins
    expected_diff = []
    for path, src, owner in entries:
        raw = git(evidence, "show", source_commit + ":" + src.as_posix())
        assert raw == (evidence / src).read_bytes()
        blob = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
        already = git(official, "ls-tree", base, "--", path).decode()
        if path == parent:
            assert blob == "85dabc01ee22d333069987f3206526bf4604fbbd"
        if already:
            assert path == parent and blob in already
        else:
            target = official / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(raw)
            git(official, "add", "--sparse", "--", path)
            expected_diff.append("A\t" + path)
        evidenced = out / "input" / path
        evidenced.parent.mkdir(parents=True, exist_ok=True)
        evidenced.write_bytes(raw)
        report["sources"][path] = {"worker_path": str(src), "author_role": owner, "git_blob": blob,
                                   "sha256": hashlib.sha256(raw).hexdigest(), "on_base": bool(already)}
    git(official, "-c", "user.name=W68 official verification", "-c", "user.email=verification@users.noreply.github.com",
        "commit", "-qm", "Check exact W68 bipartite reduction and proof against signed W103 prerequisite")
    report["staged_commit"] = git(official, "rev-parse", "HEAD").decode().strip()
    report["staged_tree"] = git(official, "rev-parse", "HEAD^{tree}").decode().strip()
    diff = git(official, "diff", "--name-status", base, "HEAD").decode().splitlines()
    assert sorted(diff) == sorted(expected_diff)
    report["diff"] = diff
    for path, _, _ in entries:
        label = "parent" if path == parent else "reduction" if path == red else "proof"
        lint = json.loads(record(label + "-lint", official, ["python3", "-I", "tools/lint.py", path, "data/catalog.json"]))
        assert lint["file"] == path and lint["ok"] and lint["errors"] == []
        if path == red:
            assert lint["target"] == "OMA.R_" + parent_id.replace(".", "_") + ".H2"
            assert len(lint["hypotheses"]) == 2 and lint["prerequisite"] == parent
        if path == step:
            assert lint["target"] == "OMA.R_" + rid.replace(".", "_") + ".H1"
            assert lint["theorem"] == "OMA.solution" and lint["prerequisite"] == red
        verdict_path = out / (label + "-verdict.json")
        record(label + "-kernel", official, ["bash", "tools/check.sh", path, str(verdict_path)])
        verdict = json.loads(verdict_path.read_bytes())
        assert verdict["file"] == path and verdict["verdict"] == "accepted" and verdict["ok"]
        assert hashlib.sha256((official / path).read_bytes()).hexdigest() == report["sources"][path]["sha256"]
    report["accepted"] = True


try:
    main()
except Exception as exc:
    report["error"] = repr(exc)
    raise
finally:
    save()
