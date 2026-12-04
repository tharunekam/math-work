#!/usr/bin/env python3
"""Reuse the accepted PatternCover object, then check two modules sequentially.

Run only after the root's PatternCover export has succeeded and the preceding
memory-intensive Lean gate has exited. This is a finite-helper verifier, not
the official checker for an Erdős 77 submission.
"""

from __future__ import annotations

import datetime
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parent.parent
BUILD = HERE / "build-saturation"
SUPPORT = HERE / "build-certificate"
HELPER = HERE / "check_helper.py"
EXPECTED_PATTERN = "4036a88bac3b2bf5ffe71c523ef581423793571d54683b78555457a207c7e667"
EXPECTED_EXTENSION = "75f3466399c52d0110dd66e2b25474edaf24d980b95419891d1f5dc7863783fc"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def emit(**fields: object) -> None:
    print(json.dumps(fields), flush=True)


def read_accepted(source: Path, receipt_path: Path, olean: Path) -> dict:
    receipt = json.loads(receipt_path.read_text())
    assert receipt["exit_code"] == 0
    if "accepted_helpers" in receipt:
        assert receipt["accepted_helpers"]
        assert not receipt["warnings"] and not receipt["errors"]
    assert receipt["source_sha256"] == digest(source)
    assert receipt["olean_sha256"] == digest(olean)
    return receipt


def export_module(name: str, dependencies: dict) -> dict:
    source = HERE / f"{name}.lean"
    source_hash = digest(source)
    copied = BUILD / source.name
    receipt_path = copied.with_suffix(".receipt.json")
    olean = BUILD / f"{name}.olean"
    if receipt_path.exists() and olean.exists():
        previous = json.loads(receipt_path.read_text())
        if (previous.get("accepted_helpers")
                and previous.get("source_sha256") == source_hash
                and previous.get("olean_sha256") == digest(olean)
                and previous.get("dependencies") == dependencies):
            emit(event="reused_accepted_module", module=name,
                 source_sha256=source_hash, receipt=str(receipt_path))
            return previous
    shutil.copy2(source, copied)
    command = [
        sys.executable, str(HELPER), str(copied),
        "--search-path", str(BUILD), "--search-path", str(SUPPORT),
        "--output", str(BUILD / f"{name}.olean"), "--timeout", "1200",
    ]
    emit(event="stage_started", module=name, source_sha256=source_hash,
         utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
    with (BUILD / f"{name}.driver.log").open("w") as driver_log:
        result = subprocess.run(command, cwd=WORKSPACE, stdout=driver_log,
                                stderr=subprocess.STDOUT)
    assert source_hash == digest(source), "Canonical source changed during its check"
    assert source_hash == digest(copied), "Private source changed during its check"
    if result.returncode:
        emit(event="stage_failed", module=name, exit_code=result.returncode,
             receipt=str(receipt_path))
        log_path = copied.with_suffix(".log")
        if log_path.exists():
            print(log_path.read_text(), flush=True)
        raise SystemExit(result.returncode)
    receipt = read_accepted(copied, receipt_path, BUILD / f"{name}.olean")
    receipt["canonical_source"] = str(source)
    receipt["dependencies"] = dependencies
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
    emit(event="stage_accepted", module=name, seconds=receipt["elapsed_seconds"],
         source_sha256=source_hash, olean_sha256=receipt["olean_sha256"],
         receipt=str(receipt_path))
    return receipt


def main() -> None:
    BUILD.mkdir(parents=True, exist_ok=True)
    assert digest(HERE / "PatternCover.lean") == EXPECTED_PATTERN
    assert digest(HERE / "ExtensionPatterns.lean") == EXPECTED_EXTENSION
    pattern = read_accepted(HERE / "PatternCover.lean",
                            HERE / "PatternCover.receipt.json",
                            BUILD / "PatternCover.olean")
    support = read_accepted(SUPPORT / "Support.lean",
                            SUPPORT / "Support.import-build.receipt.json",
                            SUPPORT / "Support.olean")
    dependencies = {
        "Support": {"source_sha256": support["source_sha256"],
                    "olean_sha256": support["olean_sha256"]},
        "PatternCover": {"source_sha256": pattern["source_sha256"],
                         "olean_sha256": pattern["olean_sha256"]},
    }
    emit(event="reused_accepted_dependencies", dependencies=dependencies)
    extension = export_module("ExtensionPatterns", dependencies)
    dependencies["ExtensionPatterns"] = {
        "source_sha256": extension["source_sha256"],
        "olean_sha256": extension["olean_sha256"],
    }
    saturation = export_module("SaturationCensus", dependencies)
    for suffix in (".log", ".receipt.json"):
        shutil.copy2(BUILD / ("SaturationCensus" + suffix),
                     HERE / ("SaturationCensus" + suffix))
    checkpoint = HERE / "checkpoints/saturation_census_m1"
    checkpoint.mkdir(parents=True, exist_ok=True)
    for name in ("SaturationCensus.lean", "SaturationCensus.log",
                 "SaturationCensus.receipt.json", "ExtensionPatterns.lean",
                 "PatternCover.lean"):
        shutil.copy2(HERE / name, checkpoint / name)
    emit(event="checkpoint_frozen", checkpoint=str(checkpoint),
         source_sha256=saturation["source_sha256"], accepted=True)


if __name__ == "__main__":
    main()
