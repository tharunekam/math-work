"""Check the generic interval bitmap lemmas with the stock Lean kernel."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import time


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--directory", type=Path, required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    args = parser.parse_args()
    lean = args.lean.resolve()
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise SystemExit("The supplied compiler does not match the official pin")

    expected = {
        "WindowSound.lean": [
            "'A262982Window.clippedShift_sound' depends on axioms: [propext, Quot.sound]",
            "'A262982Window.pairFold_sound' depends on axioms: [propext, Quot.sound]",
            "'A262982Window.projected_mask' depends on axioms: [propext, Classical.choice, Quot.sound]",
        ],
        "WindowGlue.lean": [
            "'test_window_rep' depends on axioms: [propext, Quot.sound]",
            "'test_window_inv' depends on axioms: [propext, Quot.sound]",
        ],
    }
    rows = []
    for filename, expected_lines in expected.items():
        path = (args.directory / filename).resolve()
        command = [str(lean), str(path)]
        start = time.monotonic()
        result = subprocess.run(command, capture_output=True, text=True)
        row = {
            "file": filename,
            "source_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "command": command,
            "returncode": result.returncode,
            "stdout": result.stdout,
            "stderr": result.stderr,
            "seconds": time.monotonic() - start,
        }
        row["accepted"] = (
            result.returncode == 0
            and result.stdout.splitlines() == expected_lines
            and result.stderr == ""
        )
        rows.append(row)
        receipt = {
            "lean": version,
            "scope": "Generic clipped bitmap soundness and the universally quantified representation bridge",
            "registered_theorem_checked": False,
            "checks": rows,
        }
        args.receipt.write_text(json.dumps(receipt, indent=2) + "\n")
        print(filename, row["accepted"], flush=True)
        if not row["accepted"]:
            raise SystemExit("Kernel diagnostics or the axiom report differed from the expected result")


if __name__ == "__main__":
    main()
