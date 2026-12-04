"""Native row-for-row readback of the inferred geometry records."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import time

HERE = Path(__file__).resolve().parent


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("rows", "lean", "work", "receipt"):
        parser.add_argument(field, type=Path)
    args = parser.parse_args()
    rows, lean, work = args.rows.resolve(), args.lean.resolve(), args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    canonical = (HERE.parent / "semantics/CanonicalCNF.lean").read_text()
    start = canonical.index("def forwardTable :")
    stop = canonical.index("def tripleRank", start)
    source = "import Init\nnamespace W40Dense\n" + canonical[start:stop] + "end W40Dense\n"
    source += (HERE / "Geometry.lean.inc").read_text() + (HERE / "Readback.lean.inc").read_text()
    (work / "Readback.lean").write_text(source)
    pipeline = [[str(lean), "-j1", "-c", "Readback.c", "Readback.lean"],
                [str(lean.with_name("leanc")), "-O2", "-o", "Readback", "Readback.c"],
                ["./Readback", str(rows)]]
    checks = []
    for command in pipeline:
        begin = time.monotonic()
        process = subprocess.run(command, cwd=work, text=True, capture_output=True)
        checks.append({"command": command, "exit_code": process.returncode, "stdout": process.stdout,
                       "stderr": process.stderr, "elapsed_seconds": round(time.monotonic() - begin, 3)})
        if process.returncode:
            raise RuntimeError(json.dumps(checks[-1]))
    receipt = {"lean_version": subprocess.check_output([str(lean), "--version"], text=True).strip(),
               "purpose": "Native exhaustive inference readback; proof soundness is provided by geometric validity checks.",
               "lean_sha256": digest(work / "Readback.lean"), "inference_sha256": digest(HERE / "Geometry.lean.inc"),
               "rows_sha256": digest(rows), "row_count": len(rows.read_text().splitlines()), "checks": checks}
    args.receipt.write_text(json.dumps(receipt, indent=2) + "\n")
    print(checks[-1]["stdout"], end="")


if __name__ == "__main__":
    main()
