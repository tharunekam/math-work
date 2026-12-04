#!/usr/bin/env python3
"""Rebuild a frozen research CNF without editing the original tracked sources.

The sole runtime adapter redirects historical absolute log paths to byte-exact
restorations under this review directory. No clauses or mathematics are changed.
"""
from __future__ import annotations

import base64
from datetime import datetime, timezone
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parent
REPO = WORKSPACE / "a214294-review"
COMMIT = "d29d7f9d190fbd19a99c676c38194ee0cb184cfe"
RUN = "research/math-fleet/workers/w10/runs/20261203T1455Z-new-math"
PACKING = REPO / RUN / "packing35"
STRATEGY = PACKING / "strategy"
ARCHIVES = PACKING / "saved-evidence/20261203T1650Z"
EXPECTED_CNF = "83be4fa72fd7888a6969e7b51327f42ec8f9a302f2052955ad7c01e83268871a"
PREFIX_MAP = {
    "/tmp/w10-180210011b6a-packing": HERE / "restored-tmp",
    "/workspace/scratch/180210011b6a/packing35": HERE / "restored-workspace/packing35",
}


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def digest(path: Path) -> str:
    return sha(path.read_bytes())


def save(name: str, record: object) -> None:
    (HERE / name).write_text(json.dumps(record, indent=2) + "\n")


def relocated_path(value: object) -> Path:
    path = Path(value)
    for original, destination in PREFIX_MAP.items():
        try:
            relative = path.relative_to(original)
        except ValueError:
            continue
        return destination / relative
    return path


def main() -> None:
    started = datetime.now(timezone.utc).isoformat()
    actual_commit = subprocess.check_output(
        ["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    assert actual_commit == COMMIT, (actual_commit, COMMIT)
    manifest_path = ARCHIVES / "manifest.json"
    manifest = json.loads(manifest_path.read_text())
    restored = []
    for row in manifest["files"]:
        encoded = (ARCHIVES / row["archive"]).read_bytes()
        assert sha(encoded) == row["base64_sha256"]
        compressed = base64.b64decode(encoded)
        assert len(compressed) == row["gzip_bytes"]
        assert sha(compressed) == row["gzip_sha256"]
        original = gzip.decompress(compressed)
        assert len(original) == row["original_bytes"]
        assert sha(original) == row["original_sha256"]
        destination = relocated_path(row["source"])
        assert destination.is_relative_to(HERE)
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(original)
        restored.append({"original_path": row["source"],
                         "restored_path": str(destination),
                         "bytes": len(original), "sha256": sha(original),
                         "archive": str((ARCHIVES / row["archive"]).relative_to(REPO))})
    source_paths = [
        "strategy/inlined_c3333.py", "strategy/interface_model.py",
        "strategy/quadrant_oracle.py", "strategy/interface_symmetry.py",
        "strategy/signed_model.py", "totalizer_model.py",
        "source-audit/release-0937/prior_model.py",
        "source-audit/release-0937/local-controls.json",
        "strategy/lazy-oracle-results/result.json",
        "strategy/lazy-oracle-v3-results/result.json",
        "profile-enumeration/backbone-20261203T164334Z/ready-units.jsonl",
        "strategy/inlined-c3333-results/input.json",
        "strategy/inlined-c3333-results/result.json",
    ]
    sources = []
    for relative in source_paths:
        file = PACKING / relative
        repo_path = str(file.relative_to(REPO))
        committed = subprocess.check_output(["git", "-C", str(REPO), "show", f"{COMMIT}:{repo_path}"])
        assert file.read_bytes() == committed, repo_path
        sources.append({"path": repo_path, "sha256": sha(committed), "bytes": len(committed)})
    save("restoration.json", {
        "source_commit": COMMIT, "source_repository": "tharunekam/math-work",
        "source_run": RUN, "archive_manifest_sha256": digest(manifest_path),
        "runtime_adapter": "Only inlined_c3333.Path is rebound to relocated_path after import; no original source bytes change.",
        "path_prefix_map": {k: str(v) for k, v in PREFIX_MAP.items()},
        "restored_files": restored, "source_files": sources,
    })
    sys.path[:0] = [str(WORKSPACE / "review-deps"), str(STRATEGY)]
    import inlined_c3333 as original_builder
    assert digest(Path(original_builder.__file__)) == "8b800c6af56daf74dc4b519190e5a2a87c405dfbda0b20934985acf07a2406f3"
    original_builder.Path = relocated_path
    model = original_builder.build()
    assert model["variables"] == 18642
    assert len(model["clauses"]) == 352737
    assert model["manifest"]["input_sha256"] == EXPECTED_CNF
    cnf_path = HERE / "complete-c3333.cnf"
    with cnf_path.open("w", encoding="ascii", newline="\n") as stream:
        stream.write(f"p cnf {model['variables']} {len(model['clauses'])}\n")
        for clause in model["clauses"]:
            stream.write(" ".join(map(str, clause)) + " 0\n")
    assert digest(cnf_path) == EXPECTED_CNF
    controls = original_builder.positive_controls(model)
    assert controls["status"] == "PASS"
    save("rebuilt-input.json", model["manifest"])
    save("positive-controls.json", controls)
    for source in sources:
        assert digest(REPO / source["path"]) == source["sha256"], source["path"]
    result = {"status": "EXACT_CNF_REBUILT", "started_utc": started,
              "finished_utc": datetime.now(timezone.utc).isoformat(),
              "source_commit": COMMIT, "cnf": str(cnf_path),
              "cnf_sha256": EXPECTED_CNF, "cnf_bytes": cnf_path.stat().st_size,
              "variables": 18642, "clauses": 352737,
              "positive_controls": controls["status"],
              "original_source_bytes_unchanged": True,
              "mathematical_unsat_certified": False,
              "scope": "Exact strengthened C3333X3 CNF reconstruction only; all semantic and formal proof obligations remain separate."}
    save("rebuild-result.json", result)
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
