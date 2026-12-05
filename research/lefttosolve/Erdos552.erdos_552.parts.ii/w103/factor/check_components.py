"""Compile the component proofs with the standalone Lean executable."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    parser.add_argument("--normalization", action="store_true", help="Also check the full-gadget restoration cases and cut normalization")
    options = parser.parse_args()
    lean = Path(shutil.which(options.lean) or options.lean).resolve(strict=True)
    base = Path(__file__).resolve().parent
    runs = []
    with tempfile.TemporaryDirectory() as temporary:
        build = Path(temporary)
        env = dict(os.environ, LEAN_PATH=str(build))
        modules = ["RestoreComponent", "FiniteRestore", "CloudContraction", "CoreParity"]
        if options.normalization:
            modules.extend(["RestoreCases", "NormalizeCuts", "AnchorRecode", "StepDeficiency", "TerminalPairs"])
        for name in modules:
            source = base / f"{name}.lean"
            cmd = [str(lean), "-j1", "-o", str(build / f"{name}.olean"), source.name]
            result = subprocess.run(cmd, cwd=base, env=env, capture_output=True, text=True)
            runs.append({
                "source": source.name,
                "source_sha256": digest(source),
                "exit": result.returncode,
                "stdout": result.stdout,
                "stderr": result.stderr,
            })
            if result.returncode or "sorryAx" in result.stdout:
                break
    receipt = {
        "lean": subprocess.check_output([lean, "--version"], text=True).strip(),
        "lean_executable_sha256": digest(lean),
        "modules": runs,
        "scope": "Finite path components and their cardinality in the half-edge matching gadget.",
    }
    print(json.dumps(receipt, indent=2))
    return int(any(run["exit"] or "sorryAx" in run["stdout"] for run in runs))


if __name__ == "__main__":
    raise SystemExit(main())
