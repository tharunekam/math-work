"""Validate the seven original stock receipts and reconstruct the clean submission tree."""
import argparse
import hashlib
import json
import os
from datetime import datetime
from pathlib import Path
import subprocess


FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
STOCK_FORMATS = {
    ".github/workflows/w402-paged-stock.yml": ("paged-stock-packet.json", "w402-paged-stock"),
    ".github/workflows/w402-verified-stock.yml": ("verified-stock-packet.json", "w402-verified-stock"),
    ".github/workflows/w402-verified-stock-ubuntu22.yml": ("verified-stock-packet.json", "w402-verified-stock"),
    ".github/workflows/w402-reduced-stock.yml": ("self-contained-packet.json", "w402-reduced-stock"),
}
LANES = {"pilot": [0, 1, 6], "group0": [2], "group1": [3], "group2": [4], "group3": [5]}


def git(root, *args, data=None):
    return subprocess.check_output(["git", "-C", str(root), *args], input=data)


def oid(root, obj):
    return git(root, "rev-parse", "--verify", obj).decode().strip()


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def validate_receipts(worker, manifest, receipts, run_id, run, jobs, output, prefix):
    source = run["head_sha"]
    if (str(run["id"]) != str(run_id) or run["head_branch"] != "research/math-fleet/w402"
            or run["path"] not in STOCK_FORMATS
            or run["status"] != "completed" or run["conclusion"] != "success"
            or run["repository"]["full_name"] != "tharunekam/math-work"):
        raise ValueError("first stock run identity or conclusion differs")
    files = manifest["files"]
    if len(files) != 7 or sorted(f["index"] for f in files) != list(range(7)):
        raise ValueError("expected the complete seven-file proof")
    if [f["index"] for f in files] != list(range(7)):
        raise ValueError("manifest file order differs")
    expected_jobs = {"prepare"} | {"stock (" + lane + ")" for lane in LANES}
    if {j["name"] for j in jobs} != expected_jobs or any(
            j["conclusion"] != "success" or j["status"] != "completed" or j["run_id"] != run["id"]
            for j in jobs):
        raise ValueError("first stock jobs are incomplete")
    by_name = {j["name"]: j for j in jobs}
    rows = []
    expected_sums = "".join(f["sha256"] + "  " + f["path"] + "\n" for f in files).encode()
    for lane, indices in LANES.items():
        folder = receipts / f"{prefix}-{lane}-{run_id}"
        versions = (folder / "revisions.txt").read_text().splitlines()
        if versions != [manifest["canonical"], FORMAL, MATHLIB, source]:
            raise ValueError("first run provenance differs in " + lane)
        if (folder / "source-sha256.txt").read_bytes() != expected_sums:
            raise ValueError("source checksum manifest differs in " + lane)
        if (folder / "selection.txt").read_text().splitlines() != [files[i]["path"] for i in indices]:
            raise ValueError("lane coverage differs: " + lane)
        version = (folder / "lean-version.txt").read_text().strip()
        if LEAN not in version or "4.33.1" not in version:
            raise ValueError("Lean provenance differs in " + lane)
        for i in indices:
            f = files[i]
            stem = Path(f["path"]).stem
            raw = (folder / (stem + "-verdict.json")).read_bytes()
            verdict = json.loads(raw)
            if (verdict["file"] != f["path"] or verdict["verdict"] != "accepted"
                    or verdict["ok"] is not True
                    or (folder / (stem + "-checker.exit")).read_text().strip() != "0"
                    or (folder / (stem + "-command.txt")).read_text().strip() !=
                    f"bash /repo/tools/check.sh {f['path']} /out/verdict.json"):
                raise ValueError("original accepted verdict or exact command missing: " + f["path"])
            data = (worker / f["source"]).read_bytes()
            if len(data) != f["bytes"] or sha(data) != f["sha256"]:
                raise ValueError("verified source bytes differ: " + f["path"])
            dest = output / "original-verdicts" / (stem + ".json")
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(raw)
            rows.append({"index": i, "path": f["path"], "source_sha256": f["sha256"],
                         "source_bytes": len(data), "verdict_sha256": sha(raw),
                         "job": by_name["stock (" + lane + ")"]["id"], "lean_version": version})
    return sorted(rows, key=lambda row: row["index"])


def reconstruct_tree(canonical, worker, manifest, spec, output):
    """Create the seven-file commit from its registered base using only verified source bytes."""
    base = spec["base"]
    if oid(canonical, "HEAD") != base or git(canonical, "status", "--porcelain"):
        raise ValueError("reconstruction must start at the exact clean canonical base")
    stamp = datetime.strptime(spec["created_at"], "%Y-%m-%dT%H:%M:%SZ").strftime("%Y-%m-%dT%H:%M:%SZ")
    files = manifest["files"]
    additions = []
    for item in files:
        name = item["path"]
        path = canonical / name
        content = (worker / item["source"]).read_bytes()
        if len(content) != item["bytes"] or sha(content) != item["sha256"]:
            raise ValueError("source changed before clean commit: " + name)
        if git(canonical, "ls-tree", base, "--", name):
            if git(canonical, "show", base+":"+name) != content:
                raise ValueError("canonical source conflicts with the checked proof: " + name)
            continue
        if path.exists():
            raise ValueError("untracked path would be overwritten: " + name)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)
        additions.append(name)
    if not additions:
        raise ValueError("all seven exact sources are already canonical")
    git(canonical, "add", "--", *additions)
    tree = git(canonical, "write-tree").decode().strip()
    identity = dict(os.environ)
    for role in ["AUTHOR", "COMMITTER"]:
        identity["GIT_" + role + "_NAME"] = "Math fleet W402"
        identity["GIT_" + role + "_EMAIL"] = "w402@math-fleet.invalid"
        identity["GIT_" + role + "_DATE"] = stamp
    head = subprocess.check_output(
        ["git", "-C", str(canonical), "commit-tree", tree, "-p", base],
        input=b"Prove the bounded two-defect Erdos 64 graph theorem\n", env=identity,
    ).decode().strip()
    git(canonical, "checkout", "--detach", head)
    pack = git(canonical, "pack-objects", "--stdout", "--revs", data=(head+"\n^"+base+"\n").encode())
    if pack[:4] != b"PACK":
        raise ValueError("invalid Git object archive")
    (output / "objects.pack").write_bytes(pack)
    return head, {"path": "objects.pack", "bytes": len(pack), "sha256": sha(pack),
                  "base": base, "head": head, "tree": tree, "timestamp": stamp}


def check_tree(canonical, manifest, base, head):
    if oid(canonical, "HEAD") != head:
        raise ValueError("clean checkout does not match the publication request")
    parents = git(canonical, "show", "-s", "--format=%P", head).decode().strip().split()
    if parents != [base]:
        raise ValueError("the clean commit must have exactly the requested canonical parent")
    expected = set()
    for item in manifest["files"]:
        path = item["path"]
        if git(canonical, "ls-tree", base, "--", path):
            previous = git(canonical, "show", base+":"+path)
            if len(previous) != item["bytes"] or sha(previous) != item["sha256"]:
                raise ValueError("existing canonical file differs from the accepted source: " + path)
        else:
            expected.add(path)
    if not expected:
        raise ValueError("no new checked sources remain to submit")
    changed = git(canonical, "diff-tree", "-r", "--no-commit-id", "--name-status", "-z", base, head)
    fields = changed.decode().split("\0")
    if fields.pop() != "" or len(fields) != 2 * len(expected):
        raise ValueError("unexpected changes in the clean tree")
    if {p for status, p in zip(fields[::2], fields[1::2]) if status == "A"} != expected:
        raise ValueError("the clean tree must add exactly the remaining accepted files")
    for r in manifest["checked_paths"][:3]:
        if oid(canonical, base + ":" + r["p"]) != r["blob"]:
            raise ValueError("the registered upstream prerequisite or checker changed: " + r["p"])
    rows = []
    for f in manifest["files"]:
        raw = git(canonical, "show", head + ":" + f["path"])
        if (len(raw) != f["bytes"] or sha(raw) != f["sha256"]
                or (canonical / f["path"]).read_bytes() != raw):
            raise ValueError("clean committed source differs: " + f["path"])
        rows.append({"path": f["path"], "blob": oid(canonical, head + ":" + f["path"]),
                     "bytes": len(raw), "sha256": sha(raw)})
    return rows


def main(worker, canonical, request, receipts, jobs, run, output):
    first_run = json.loads(run.read_bytes())
    if first_run.get("path") not in STOCK_FORMATS:
        raise ValueError("unrecognized original stock workflow")
    manifest_name, prefix = STOCK_FORMATS[first_run["path"]]
    manifest = json.loads((worker / "checker" / manifest_name).read_bytes())
    spec = json.loads(request.read_bytes())
    output.mkdir(exist_ok=True, parents=True)
    if spec["repository"] != "tharunekam/open-math-agents" or spec["upstream"] != "lefttosolve2/open-math-agents":
        raise ValueError("wrong fork or canonical upstream")
    accepted = validate_receipts(worker, manifest, receipts, spec["stock_run"], first_run,
                                 json.loads(jobs.read_bytes())["jobs"], output, prefix)
    mode = spec.get("transport", "fork")
    archive = None
    if mode == "fork":
        head = spec["head"]
    elif mode == "reconstruct":
        head, archive = reconstruct_tree(canonical, worker, manifest, spec, output)
    else:
        raise ValueError("unknown source of clean commit")
    committed = check_tree(canonical, manifest, spec["base"], head)
    for f in manifest["files"]:
        dest = output / "files" / f["path"]
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.write_bytes((canonical / f["path"]).read_bytes())
    for lane, indices in LANES.items():
        (output / (lane + ".txt")).write_bytes("".join(manifest["files"][i]["path"] + "\n" for i in indices).encode())
    (output / "sha256.txt").write_bytes("".join(f["sha256"] + "  " + f["path"] + "\n" for f in manifest["files"]).encode())
    report = {"base": spec["base"], "head": head, "transport": mode, "objects": archive, "tree": oid(canonical, "HEAD^{tree}"),
              "registered_parent": {"path": manifest["parent_path"], "blob": manifest["parent_blob"]},
              "original_stock": spec["stock_run"], "original_manifest": manifest_name, "original_receipts": accepted, "clean_files": committed}
    (output / "clean-tree.json").write_bytes(json.dumps(report, indent=2).encode() + b"\n")
    print(json.dumps(report), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["worker", "canonical", "request", "receipts", "jobs", "run", "output"]:
        parser.add_argument(name, type=Path)
    main(**vars(parser.parse_args()))
