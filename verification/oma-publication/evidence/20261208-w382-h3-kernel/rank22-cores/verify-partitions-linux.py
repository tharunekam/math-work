"""Compile the forced-prefix theorem and its concrete cases with the exact Linux Lean release."""
import hashlib
import importlib.util
import os
from pathlib import Path
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
INPUT_SHA = "3c3ac79afb358e3356774098ce306eb195bbe8ba"
KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
TOP = ("H2PartitionBounds", "H2PartitionExamples")


def main():
    spec = importlib.util.spec_from_file_location("verifier", HERE / "verify_windows.py")
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    verifier.PATTERN_MODULES = TOP
    verifier.WORK = Path(os.environ["RUNNER_TEMP"]) / "w382-linux-partitions"
    verifier.RESULT = Path("partition-kernel-results").resolve()
    verifier.WORK.mkdir()
    verifier.RESULT.mkdir(exist_ok=True)
    lean = Path(os.environ["LEAN_BINARY"]).resolve(strict=True)
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    report = {"proof_input": INPUT_SHA, "workflow_head": os.environ["GITHUB_SHA"],
              "version": version, "modules": [], "complete": False}
    try:
        if KERNEL not in version or "version 4.33.1" not in version:
            raise ValueError("Unexpected Lean compiler: " + version)
        order = verifier.bind_inputs()
        report["compile_order"] = order
        for name in order:
            verifier.check(lean, name, report)
            verifier.save("receipt.json", report)
        if any(not row.get("axioms") for row in report["modules"] if row["module"] in TOP):
            raise ValueError("A public axiom report is missing.")
        with tarfile.open(verifier.RESULT / "native-imports.tar.gz", "w:gz") as bundle:
            for path in sorted(verifier.WORK.glob("*.olean*")):
                bundle.add(path, arcname=path.name, recursive=False)
        report["native_imports_sha256"] = hashlib.sha256((verifier.RESULT / "native-imports.tar.gz").read_bytes()).hexdigest()
        report["complete"] = True
    finally:
        verifier.save("receipt.json", report)


if __name__ == "__main__":
    main()
