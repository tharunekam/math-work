"""Bind the four stock checker verdicts to their archived proof bytes."""

import hashlib
import json
from pathlib import Path
import re
import zipfile


HERE = Path(__file__).resolve().parent
ARCHIVE_SHA256 = "03ecd9f224eec5c3e70a3ba9d699bb26f8ed624f73d45094d5b9fe30dcf9819a"
MANIFEST_SHA256 = "ac3ce5bd4c0cd0ef25493344ef42f550e8d30e9419f332a0b34ba8a90e75f003"
PACKAGE_COMMIT = "b5147b430ffe13b764a34a168cb1aa21e3aa152d"
AUDIT = re.compile(r"(?m)^(OMA_AUDIT_[a-f0-9]+)\r?\n'OMA\.solution' depends on axioms: \[propext, Classical\.choice, Quot\.sound\]\s*\Z")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    archive = HERE / "artifact.zip"
    assert archive.stat().st_size == 18105 and digest(archive.read_bytes()) == ARCHIVE_SHA256
    manifest = (HERE / "registered-proof-tree.json").read_bytes()
    package = json.loads((HERE / "raw-cuts-stock-package.json").read_bytes())
    assert digest(manifest) == package["registered_manifest_sha256"] == MANIFEST_SHA256
    registered = {row["path"]: row for row in json.loads(manifest)["files"]}
    assert len(registered) == 22
    verified = []
    with zipfile.ZipFile(archive) as outputs:
        assert outputs.testzip() is None and len(outputs.namelist()) == len(set(outputs.namelist())) == 25
        pins = {"work.sha": PACKAGE_COMMIT, "canonical.sha": package["checker_commit"],
                "formal.sha": package["formal_commit"], "mathlib.sha": package["mathlib_commit"]}
        assert all(outputs.read(name).decode().strip() == value for name, value in pins.items())
        assert b"819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in outputs.read("lean-version.txt")
        assert json.loads(manifest)["registered_source_commit"] == package["source_commit"]
        targets = outputs.read("targets.txt").decode().splitlines()
        assert len(set(targets)) == len(targets) == 4
        assert targets == [entry["path"] for entry in package["targets"]]
        preflight = {r["path"]: r for r in json.loads(outputs.read("all-registered-preflight.json"))}
        assert preflight.keys() == registered.keys()
        for rel, entry in registered.items():
            check = preflight[rel]
            assert (check["bytes"], check["sha256"]) == (entry["utf8_bytes"], entry["sha256"])
            assert check["returncode"] == 0 and check["verdict"]["ok"] and not check["verdict"]["errors"]
        for entry in package["targets"]:
            rel = entry["path"]
            assert registered[rel] == entry
            source = (HERE / rel).read_bytes()
            sha = digest(source)
            git_blob = hashlib.sha1(f"blob {len(source)}\0".encode() + source).hexdigest()
            assert len(source) == entry["utf8_bytes"] <= 524288
            assert (git_blob, sha) == (entry["git_blob"], entry["sha256"])
            name = Path(rel).name
            lint = json.loads(outputs.read(name + "-lint.json"))
            assert lint == preflight[rel]["verdict"] and lint["file"] == rel
            verdict_bytes = outputs.read(name + "-verdict.json")
            verdict = json.loads(verdict_bytes)
            assert all(verdict[k] == v for k, v in lint.items())
            assert verdict["target"] == "OMA." + lint["imports"].split(".")[-1] + "." + name.split(".")[-2]
            assert verdict["prerequisite"] == entry["parent"] and verdict["theorem"] == "OMA.solution"
            assert verdict["verdict"] == "accepted" and verdict["errors"] == []
            assert verdict["reason"] == "kernel accepted; axioms within propext, Classical.choice, Quot.sound"
            assert outputs.read(name + "-check.exit").strip() == b"0"
            audit = AUDIT.search(verdict["log"])
            assert audit, name
            verified.append(dict(path=rel, target=verdict["target"], prerequisite=entry["parent"],
                                 bytes=len(source), sha256=sha, git_blob=git_blob, checker_exit=0,
                                 verdict=verdict["verdict"], verdict_sha256=digest(verdict_bytes),
                                 audit=audit.group(1), axioms=["propext", "Classical.choice", "Quot.sound"]))
    print(json.dumps({"run": 47732696700, "job": 146345487689, "artifact": 16087796070,
                      "archive_sha256": ARCHIVE_SHA256, "registered_lint_passes": len(registered),
                      "verified_leaves": verified}, indent=2))


if __name__ == "__main__":
    main()
