#!/usr/bin/env python3
"""Authenticate the exact current-stock growth result after its GitHub job completes.

Inputs are the ZIP returned by download_workflow_artifact, the matching artifact
object returned by fetch_workflow_run_artifacts, and the structured jobs object
returned by fetch_workflow_run_jobs. No downloaded code is executed.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import zipfile


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_hash(kind, data):
    return hashlib.sha1(kind.encode() + b" " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("artifact_metadata", type=Path)
    parser.add_argument("jobs_metadata", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    expected = json.loads((Path(__file__).parent / "expected-growth-r2-run-48444155862.json").read_bytes())
    artifact = json.loads(args.artifact_metadata.read_bytes())
    if "artifacts" in artifact:
        matches = [a for a in artifact["artifacts"] if a["name"].startswith(expected["artifact_name_prefix"])]
        require(len(matches) == 1, "expected exactly one matching run artifact")
        artifact = matches[0]
    require(artifact["name"].startswith(expected["artifact_name_prefix"]), "wrong artifact name")
    require(not artifact["expired"], "artifact has expired")
    require(artifact["workflow_run"]["id"] == expected["run_id"], "wrong artifact run")
    require(artifact["workflow_run"]["head_sha"] == expected["harness_commit"], "wrong harness commit")
    jobs_data = json.loads(args.jobs_metadata.read_bytes())
    jobs = jobs_data["jobs"]
    jobs = [j for j in jobs if j["id"] == expected["job_id"]]
    require(len(jobs) == 1, "expected exact registered job")
    job = jobs[0]
    require(job["run_id"] == expected["run_id"], "wrong job run")
    require(job["status"] == "completed" and job["conclusion"] == "success", "job is not completed success")
    archive_bytes = args.archive.read_bytes()
    archive_hash = sha256(archive_bytes)
    require(artifact["digest"] == "sha256:" + archive_hash, "ZIP digest disagrees with GitHub metadata")
    require(artifact["size_in_bytes"] == len(archive_bytes), "ZIP size disagrees with GitHub metadata")
    results = []
    with zipfile.ZipFile(args.archive) as z:
        names = z.namelist()
        require(len(names) == len(set(names)), "duplicate archive paths")
        require(all(not n.startswith("/") and ".." not in Path(n).parts for n in names), "unsafe archive paths")

        def raw(path):
            return z.read(path)

        def text(path):
            return raw(path).decode("utf-8").strip()

        def obj(path):
            return json.loads(raw(path))

        require(text("research-commit.txt") == expected["harness_commit"], "wrong recorded harness")
        platform = obj("platform.json")
        require(platform == expected["platform"], "runtime differs from the exact pinned platform")
        require(text("lean-version.txt") == platform["lean"], "Lean version records disagree")
        checker_tree = {}
        for line in text("checker-tree.txt").splitlines():
            left, path = line.split("\t", 1)
            checker_tree[path] = left.split()[2]
        for path, blob in expected["checker_blobs"].items():
            require(checker_tree.get(path) == blob, "wrong stock checker input: " + path)

        for case in expected["files"]:
            prefix = "file-" + str(case["number"]) + "/"
            source = raw(prefix + "source.lean")
            require(sha256(source) == case["sha256"], "wrong source SHA-256")
            require(git_hash("blob", source) == case["blob"], "wrong source Git blob")
            require(text(prefix + "source.git-blob") == case["blob"], "recorded source blob disagrees")
            require(text(prefix + "source.sha256").split() == [case["sha256"], case["file"]], "recorded source hash disagrees")
            require(text(prefix + "source-path.txt") == case["file"], "wrong source path")
            require(text(prefix + "harness-commit.txt") == expected["harness_commit"], "wrong per-file harness")
            require(text(prefix + "source-commit.txt") == case["commit"], "wrong per-file source commit")
            require(text(prefix + "commit.txt") == case["commit"], "wrong checked commit")
            require(text(prefix + "parent.txt") == case["parent"], "wrong checked parent")
            commit = raw(prefix + "commit-object.txt")
            require(git_hash("commit", commit) == case["commit"], "commit object does not hash to the claimed commit")
            parents = re.findall(rb"(?m)^parent ([0-9a-f]{40})$", commit.split(b"\n\n", 1)[0])
            require(parents == [case["parent"].encode()], "commit object parent disagrees")
            require(text(prefix + "exit-code.txt") == "0", "stock checker did not exit zero")
            verdict = obj(prefix + "verdict.json")
            require(verdict["ok"] is True and verdict["verdict"] == "accepted", "stock verdict is not accepted")
            for key in ("file", "theorem", "imports", "target", "type"):
                require(verdict[key] == case[key], "wrong verdict field: " + key)
            if case["type"] == "reduction":
                require(len(verdict["hypotheses"]) == 2, "wrong reduction arity")
            log = verdict["log"]
            parts = re.split(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", log)
            require(len(parts) == 2, "expected exactly one audit marker")
            require("OMA guard: ok" in parts[0].splitlines(), "current stock guard acknowledgment missing")
            audit = " ".join(parts[1].split())
            match = re.fullmatch(re.escape("'" + case["theorem"] + "'") + r" (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", audit)
            require(match is not None, "malformed final axiom report")
            axioms = {x.strip() for x in (match[1] or "").split(",") if x.strip()}
            require(axioms <= {"propext", "Classical.choice", "Quot.sound"}, "forbidden axiom in report")
            lint = obj(prefix + "lint.json")
            require(lint["ok"] is True, "lint did not accept source")
            for key in ("file", "theorem", "imports", "target", "type"):
                require(lint[key] == case[key], "wrong lint field: " + key)
            results.append({**case, "verdict": "accepted", "exit_code": 0,
                            "verdict_sha256": sha256(raw(prefix + "verdict.json")),
                            "guard_acknowledged": True, "axioms": sorted(axioms),
                            "started_utc": text(prefix + "started.txt"),
                            "finished_utc": text(prefix + "finished.txt")})
    receipt = {
        "verified_utc": datetime.now(timezone.utc).isoformat(),
        "verification": "Authenticated GitHub Actions artifact, exact stock source and commit bindings; this script does not execute Lean",
        "repository": expected["repository"], "run_id": expected["run_id"], "job_id": expected["job_id"],
        "harness_commit": expected["harness_commit"],
        "artifact_id": artifact["id"], "artifact_name": artifact["name"],
        "archive_sha256": archive_hash, "archive_bytes": len(archive_bytes),
        "platform": platform, "checker_blobs": expected["checker_blobs"],
        "base": expected["base"], "head": expected["head"], "files": results,
    }
    args.output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(args.output)


if __name__ == "__main__":
    main()
