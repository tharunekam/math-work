"""Replay W51's finite experiments from a clean checkout of a source revision."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


def main():
    base = Path(__file__).resolve().parent
    old = base.parent / "w51-rule30-20261204t2218z" / "lean"
    new = base.parent / "w51-rule30-20261205t0202z" / "lean"
    experiments = {
        "adaptive_sign": "adaptive-sign-receipt",
        "western_separation": "western-separation-receipt",
        "western_cutoffs": "western-cutoffs-receipt",
        "western_return_time": "western-return-time-receipt",
        "western_orbit": "western-orbit-receipt",
        "western_onset": "western-onset-receipt",
        "arrival_sign": "arrival-sign-receipt",
        "frozen": "frozen-simulation",
        "factorial": "factorial-receipt",
        "first_discrepancy": "first-discrepancy-receipt",
        "eastern_first_arrival": "eastern-first-arrival-receipt",
        "eastern_odd": "eastern-odd-receipt",
        "trace_recognition": "trace-recognition-receipt",
        "mirror_first": "mirror-first-receipt",
        "column_deadline": "column-deadline-receipt",
        "eastern_coordinates": "eastern-coordinates-receipt",
    }
    sources = {source.name: source for folder in (old, new) for source in folder.glob("*.lean")}
    if not sources:
        raise ValueError("No W51 research sources found")
    forbidden = re.compile(rb"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe)\b")
    for source in sources.values():
        if forbidden.search(source.read_bytes()):
            raise ValueError(f"Unexpected placeholder or unchecked command in {source.name}")
    receipts = {}
    for name, receipt in experiments.items():
        actual = subprocess.check_output([sys.executable, str(base / f"audit_{name}.py")])
        recorded = (base / "verification" / f"{receipt}.json").read_bytes()
        if json.loads(actual) != json.loads(recorded):
            raise ValueError(f"Numerical audit disagrees with {receipt}.json")
        receipts[name] = hashlib.sha256(recorded).hexdigest()
    print(json.dumps({"scanned_sources": len(sources), "matched_receipts": receipts}, indent=2))


if __name__ == "__main__":
    main()
