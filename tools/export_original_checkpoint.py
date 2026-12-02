#!/usr/bin/env python3
"""Read-only exporter of original, immutable research trees; not a proof checker."""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import tempfile
import zipfile

SPECS = {
    "suranyi": {
        "commit": "f555b9fef6b3149c18a547af40fcb446bf20dc3f",
        "prefix": "research/suranyi-matrix-trace-inequality",
        "count": 19, "bytes": 33303,
        "anchors": {
            "SuranyiCounterexample.lean": "6fec6bc4b0b9520e7c3623e3dc6d5c4f356a165c88ff4bdaabdbb48206e2c185",
            "Audit.lean": "8902972b953ee3b00871ce6bef47be1c8f753e431a5552e2b4b40a5f1421d457",
            "certificate.json": "8c4b21b8947978f3042e0a32c78a79e3a805f89ed9c429161fc5db296f1aafb1",
        },
    },
    "shallit": {
        "commit": "e18c819428c480ecf0e5b8029b154f3253595bfc",
        "prefix": "research/shallit-bctcs2014-hankel",
        "count": 1208,
        "anchors": {
            "formal/ShallitDefinitions.lean": "a7908b1cb10ec27f91eb6ece2c5ace3a0be663f8e814fdbdc8a8b64eab9babc3",
            "formal/ShallitOverlap.lean": "041b71f676ff25b6f5d52a75e4c3143f428c3528f3bf39b23e16b16456c9cb41",
            "formal/ShallitSquareExtension.lean": "f4fb5fbe0c8f9a6d111874dc00577043a685735df28eb23ad9caf24c671dcefa",
            "remaining-goal.md": "a1db85db487a0b6a01290f59b8d31577a9e3de4d5e17686795dffc881e57d41c",
            "predictor/rectangular-index-smith-border.md": "328451dda4de40dab2dd64082c79c9473df2ffd20a44cf9eec350f65af5bdd5e",
            "joint/odd_saturation/two-phase-reduction.md": "23eb19e87880787ba4a4545477ea934abe72bdbfc8ecf45ef13b7af01cd6b998",
        },
    },
}


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def blob_sha(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def add_tree(zf, repo, lane, spec):
    commit, prefix = spec["commit"], spec["prefix"]
    require(git(repo, "rev-parse", "--verify", commit + "^{commit}").decode().strip() == commit,
            "Unexpected commit identity")
    records = git(repo, "ls-tree", "-r", "-z", "--full-tree", commit, "--", prefix + "/")
    rows, total = [], 0
    for record in records.split(b"\0"):
        if not record:
            continue
        meta, rawpath = record.split(b"\t", 1)
        mode, kind, oid = meta.decode("ascii").split()
        path = rawpath.decode("utf-8")
        require(kind == "blob" and mode in ("100644", "100755"), "Nonregular Git entry: " + path)
        require(path.startswith(prefix + "/"), "Path outside intended tree: " + path)
        rel = path[len(prefix) + 1:]
        parts = rel.split("/")
        require(all(p not in ("", ".", "..", ".git") for p in parts) and "\\" not in rel
                and not PurePosixPath(rel).is_absolute(), "Unsafe path: " + path)
        data = git(repo, "cat-file", "blob", oid)
        require(blob_sha(data) == oid, "Git blob hash mismatch: " + path)
        row = {"path": rel, "git_path": path, "mode": mode, "blob": oid,
               "bytes": len(data), "sha256": sha256(data)}
        rows.append(row)
        total += len(data)
        info = zipfile.ZipInfo(lane + "/" + rel, date_time=(2026, 12, 2, 0, 0, 0))
        info.create_system = 3
        info.external_attr = int(mode, 8) << 16
        zf.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED)
    require(len(rows) == spec["count"], f"{lane}: expected {spec['count']} files; got {len(rows)}")
    if "bytes" in spec:
        require(total == spec["bytes"], f"{lane}: byte count mismatch: {total}")
    # Some known artifacts were stored under subdirectories; suffix matching is
    # allowed only when unique. Never silently accept a missing/ambiguous anchor.
    for name, expected in spec["anchors"].items():
        matches = [r for r in rows if r["path"] == name or r["path"].endswith("/" + name)]
        require(len(matches) == 1, f"{lane}: missing/ambiguous anchor {name}")
        require(matches[0]["sha256"] == expected, f"{lane}: SHA-256 mismatch {name}")
    return {"commit": commit, "prefix": prefix, "files": len(rows), "bytes": total,
            "anchors_checked": len(spec["anchors"]), "entries": rows}


def export(repo, out, specs):
    repo, out = Path(repo).resolve(), Path(out).resolve()
    require(not out.exists(), "Refusing to overwrite output")
    root = Path(git(repo, "rev-parse", "--show-toplevel").decode().strip()).resolve()
    require(root not in out.parents, "Output must be outside source worktree")
    out.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix=".math-export-", suffix=".zip", dir=out.parent)
    os.close(fd)
    try:
        manifest = {"schema": "original-research-tree-export-v1", "lanes": {},
                    "scope": "Committed tree bytes only. No external receipts, runtime, or live ownership verified."}
        with zipfile.ZipFile(tmp, "w", compression=zipfile.ZIP_DEFLATED) as zf:
            for lane, spec in specs.items():
                manifest["lanes"][lane] = add_tree(zf, repo, lane, spec)
            zf.writestr("EXPORT_MANIFEST.json", json.dumps(manifest, indent=2, sort_keys=True) + "\n")
        with zipfile.ZipFile(tmp) as zf:
            require(zf.testzip() is None, "ZIP integrity failure")
            for lane, report in manifest["lanes"].items():
                for row in report["entries"]:
                    require(sha256(zf.read(lane + "/" + row["path"])) == row["sha256"],
                            "ZIP readback hash mismatch")
        # Same-directory hard link is atomic and fails if destination exists.
        os.link(tmp, out)
        return {"output": str(out), "zip_sha256": sha256(out.read_bytes()),
                "zip_bytes": out.stat().st_size,
                "lanes": {k: {x: v for x, v in val.items() if x != "entries"}
                          for k, val in manifest["lanes"].items()}}
    finally:
        os.unlink(tmp)


def self_test():
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        repo = base / "repo"
        repo.mkdir()
        git(repo, "init", "-q")
        git(repo, "config", "user.email", "fixture@example.invalid")
        git(repo, "config", "user.name", "Fixture")
        (repo / "research" / "test").mkdir(parents=True)
        (repo / "research/test/proof.txt").write_bytes(b"fixture\n")
        git(repo, "add", ".")
        git(repo, "commit", "-qm", "fixture")
        commit = git(repo, "rev-parse", "HEAD").decode().strip()
        spec = {"commit": commit, "prefix": "research/test", "count": 1,
                "bytes": 8, "anchors": {"proof.txt": sha256(b"fixture\n")}}
        out = base / "good.zip"
        export(repo, out, {"test": spec})
        with zipfile.ZipFile(out) as zf:
            require(zf.read("test/proof.txt") == b"fixture\n", "Fixture byte mismatch")
        for name, badspec in [("count", dict(spec, count=2)),
                              ("bytes", dict(spec, bytes=9)),
                              ("hash", dict(spec, anchors={"proof.txt": "0" * 64})),
                              ("missing", dict(spec, anchors={"other.txt": "0" * 64}))]:
            target = base / (name + ".zip")
            try:
                export(repo, target, {"test": badspec})
            except ValueError:
                require(not target.exists(), "Invalid export leaked output")
            else:
                raise AssertionError("Accepted invalid " + name)
        try:
            export(repo, out, {"test": spec})
        except ValueError:
            pass
        else:
            raise AssertionError("Overwrote existing output")
        require(not git(repo, "status", "--porcelain"), "Changed source worktree")
    print(json.dumps({"self_test": "PASS", "positive": 1, "negative": 5,
                      "actual_original_export": False}))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path)
    p.add_argument("--out", type=Path)
    p.add_argument("--lane", choices=["both", *SPECS], default="both")
    p.add_argument("--self-test", action="store_true")
    args = p.parse_args()
    if args.self_test:
        self_test()
        return
    if args.repo is None or args.out is None:
        p.error("--repo and --out are required unless --self-test")
    selected = SPECS if args.lane == "both" else {args.lane: SPECS[args.lane]}
    print(json.dumps(export(args.repo, args.out, selected), indent=2))


if __name__ == "__main__":
    main()
