#!/usr/bin/env python3
"""Authenticate the three original finite proof packets without rerunning Lean."""
from __future__ import annotations

import gzip
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def check_file(path: Path, expected: str) -> bytes:
    data = path.read_bytes()
    assert sha(data) == expected, (str(path), "SHA-256 mismatch")
    return data


def reports(text: str) -> dict[str, list[str]]:
    pattern = r"'([^']+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
    result = {}
    for match in re.finditer(pattern, text):
        name = match[1]
        assert name not in result, (name, "duplicate axiom report")
        axioms = [x.strip() for x in (match[2] or "").split(",") if x.strip()]
        assert set(axioms) <= ALLOWED, (name, axioms)
        result[name] = axioms
    assert not re.sub(pattern, "", text).strip(), "Unrecognized audit output"
    return result


def main() -> None:
    objects = json.loads((HERE / "objects.json").read_text())
    object_hashes = {}
    for obj in objects:
        packed = check_file(ROOT / obj["archive"], obj["archive_sha256"])
        data = gzip.decompress(packed)
        assert len(data) == obj["bytes"] and sha(data) == obj["sha256"]
        object_hashes[Path(obj["path"]).name] = obj["sha256"]

    summary = {"status": "AUTHENTICATED_ORIGINAL_RECEIPTS", "new_lean_run": False,
               "registered_H2_solved": False, "modules": {}}
    for folder, name, count in (
        ("pair", "DecreasingPairWeight7759", 14),
        ("dyadic", "DyadicShellIdentity7759", 23),
        ("square", "FiniteSquareTelescoping7759", 10),
    ):
        base = HERE / folder
        raw = (base / "receipt.json").read_bytes()
        receipt = json.loads(raw)
        source_path = ROOT / "lemmas" / (name + ".lean")
        expected = (receipt["source"]["sha256"] if folder == "pair"
                    else receipt["source_sha256"])
        source = check_file(source_path, expected).decode()
        assert not re.search(r"\b(?:sorry|admit|unsafe|sorryAx|native_decide)\b", source)
        assert not re.search(r"^\s*axiom\b", source, re.M)
        names = {name + "." + n for n in re.findall(
            r"^(?:@\[[^\]]+\]\s*)?theorem\s+([A-Za-z0-9_]+)", source, re.M)}
        assert len(names) == count
        if folder == "dyadic":
            assert receipt["success"] and PIN in receipt["lean_version"]
            rows = [receipt["strict_compile"], receipt["separate_kernel_replay"]]
            for row in rows:
                assert row["exit_code"] == 0
                for stream in ("stdout", "stderr"):
                    check_file(base / row[stream + "_file"], row[stream + "_sha256"])
            assert "-DwarningAsError=true" in rows[0]["command"]
            messages = [json.loads(s) for s in (base / "native-compile.stdout").read_text().splitlines()]
            assert all(m["severity"] == "information" for m in messages)
            audit = "\n".join(m["data"] for m in messages)
            object_sha = receipt["object_sha256"]
        elif folder == "pair":
            assert receipt["result"] == "STRICT_COMPILE_AND_INDEPENDENT_KERNEL_ACCEPTED"
            rows = receipt["commands"]
            assert [r["label"] for r in rows] == ["version", "compile", "audit", "kernel"]
            for row in rows:
                assert row["exit_code"] == 0
                for stream in ("stdout", "stderr"):
                    data = check_file(base / row[stream]["path"], row[stream]["sha256"])
                    assert len(data) == row[stream]["bytes"]
            assert PIN in (base / "version.stdout.log").read_text()
            assert "-DwarningAsError=true" in rows[1]["argv"]
            audit = (base / "audit.stdout.log").read_text()
            type_names = re.findall(r"^(DecreasingPairWeight7759\.[A-Za-z0-9_]+)\b", audit, re.M)
            assert len(type_names) == count and set(type_names) == names
            audit = re.sub(r"^DecreasingPairWeight7759\.[A-Za-z0-9_]+[^\n]*(?:\n[ \t]+[^\n]*)*",
                           "", audit, flags=re.M)
            object_sha = receipt["object"]["sha256"]
        else:
            assert receipt["status"] == "passed" and PIN in receipt["lean_version"]
            rows = receipt["commands"]
            assert [r["label"] for r in rows] == ["compile", "axioms", "kernel"]
            for row in rows:
                assert row["exit_code"] == 0
                for stream in ("stdout", "stderr"):
                    check_file(base / row[stream], row[stream + "_sha256"])
            assert "-DwarningAsError=true" in rows[0]["command"]
            audit = (base / "axioms.stdout").read_text()
            object_sha = receipt["object_sha256"]
        found = reports(audit)
        assert set(found) == names, (name, names.symmetric_difference(found))
        assert object_hashes[name + ".olean"] == object_sha
        summary["modules"][name] = {"source_sha256": expected, "object_sha256": object_sha,
                                    "receipt_sha256": sha(raw), "named_theorems": count,
                                    "axioms": found}
    summary["total_named_theorems"] = sum(m["named_theorems"] for m in summary["modules"].values())
    (HERE / "authenticated-all.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps({k: summary[k] for k in ("status", "new_lean_run", "total_named_theorems")}))


if __name__ == "__main__":
    main()
