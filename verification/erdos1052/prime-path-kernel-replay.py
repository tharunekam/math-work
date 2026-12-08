"""Rebuild the prime-path lemmas and replay their kernels with stock Lean 4.33.1."""
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

SOURCE = Path(__file__).resolve().parents[2] / "lemmas"
COMPILER_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
DEPENDENCIES = ("UnarySupplierPath", "BranchPathGain", "BranchMultiplierInterval", "BranchPathTail")
MODULES = ("PrimePathBarrier", "PrimePathEulerLoss", "PrimePathFiniteEuler", "PrimePathBound",
           "PrimePathExamples", "PrimePathCyclotomic", "PrimePathSingleTerminal", "PrimePathSeedBounds",
           "PrimePathSharpness", "PrimePathAllExponents", "PrimePathFour", "PrimePathTwo",
           "PrimePathClassification")
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def main():
    receipt_path = Path(sys.argv[1]).resolve()
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    records = []
    with tempfile.TemporaryDirectory() as temporary:
        stage = Path(temporary)
        env = dict(os.environ, LEAN_PATH=str(stage), LEAN_NUM_THREADS="1")
        def run(args):
            process = subprocess.run(args, cwd=stage, env=env, text=True,
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            record = {"command": args, "exit_code": process.returncode, "output": process.stdout}
            records.append(record)
            receipt_path.write_text(json.dumps(records, indent=2, ensure_ascii=False) + "\n")
            print(" ".join(args), process.returncode, process.stdout, flush=True)
            process.check_returncode()
            return process.stdout

        version = run(["lean", "--version"])
        if COMPILER_COMMIT not in version:
            raise ValueError(f"unexpected compiler {version}")
        for module in (*DEPENDENCIES, *MODULES):
            name = module + ".lean"
            data = (SOURCE / name).read_bytes()
            (stage / name).write_bytes(data)
            records.append({"source": "lemmas/" + name, "sha256": hashlib.sha256(data).hexdigest()})
            run(["lean", "-j1", "-DwarningAsError=true", "-o", module + ".olean", name])
            if module in MODULES:
                run(["leanchecker", "--verbose", module])
                source = data.decode()
                ns = re.search(r"^namespace (\w+)", source, re.M)[1]
                names = [ns + "." + n for n in re.findall(r"^theorem (\w+)", source, re.M)]
                if not names:
                    raise ValueError(f"no public theorem found in {module}")
                (stage / "Audit.lean").write_text("import " + module + "\n" +
                    "".join("#print axioms " + n + "\n" for n in names))
                output = run(["lean", "-j1", "-DwarningAsError=true", "Audit.lean"])
                reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", output)
                independent = re.findall(r"'([^']+)' does not depend on any axioms", output)
                if set(names) != {n for n, _ in reports} | set(independent):
                    raise ValueError(f"incomplete axiom report for {module}")
                for n, axioms in reports:
                    if set(axioms.split(", ")) - ALLOWED_AXIOMS:
                        raise ValueError(f"unexpected axioms for {n}: {axioms}")


if __name__ == "__main__":
    main()
