"""Rebuild and independently replay the finite order certificate with stock Lean 4.33.1."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from generate import generate


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-dir", type=Path)
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    repo = here.parents[5]
    extended = here.parents[1]
    with tempfile.TemporaryDirectory() as temp:
        stage = args.build_dir.resolve() if args.build_dir else Path(temp)
        stage.mkdir(parents=True, exist_ok=True)
        original = repo / "lemmas" / "ExtendedSeed53.lean"
        blocks = generate(extended / "certificates.json", original, stage)
        for file in [original, here / "IndependentOrderCheck.lean", here / "IndependentOrderLogic.lean",
                     repo / "lemmas" / "ExtendedSeed53OrderData.lean"]:
            shutil.copyfile(file, stage / file.name)
        (stage / "FiniteOrderAudit.lean").write_text(
            "import ExtendedSeed53OrderData\n#print axioms ExtendedSeed53OrderData.order_data\n")
        modules = ["ExtendedSeed53", "IndependentOrderCheck", *blocks, "IndependentOrderAggregate",
                   "IndependentOrderLogic", "ExtendedSeed53OrderData"]
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(stage), env.get("LEAN_PATH")]))
        version = subprocess.check_output(["lean", "--version"], env=env, text=True).strip()
        if "version 4.33.1" not in version:
            raise RuntimeError("Expected stock Lean 4.33.1, observed " + version)
        result = {"lean_version": version, "source_table_sha256": digest(extended / "certificates.json"),
                  "rendered_ordered_pairs": 263, "runs": []}
        def run(cmd, source):
            proc = subprocess.run(cmd, cwd=stage, env=env, text=True, capture_output=True)
            result["runs"].append({"argv": cmd, "source_sha256": digest(stage / source),
                                   "stdout": proc.stdout, "stderr": proc.stderr, "exit": proc.returncode})
            if args.receipt:
                args.receipt.write_text(json.dumps(result, indent=2) + "\n")
            if proc.returncode:
                raise RuntimeError(str(cmd) + "\n" + proc.stdout + proc.stderr)
            return proc.stdout
        for name in modules:
            run(["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "-o", name+".olean",
                 name+".lean"], name+".lean")
        for name in modules:
            run(["leanchecker", "--verbose", name], name+".lean")
        report = run(["lean", "-j1", "-DwarningAsError=true", "FiniteOrderAudit.lean"], "FiniteOrderAudit.lean")
        trusted = {"propext", "Classical.choice", "Quot.sound"}
        if "depends on axioms:" in report:
            values = set(report.split("depends on axioms:", 1)[1].strip().strip("[]").split(", "))
            if values - trusted:
                raise ValueError("Unexpected axioms: " + repr(values - trusted))
        elif "does not depend on any axioms" not in report:
            raise ValueError("Unexpected axiom report: " + report)
        print(report.strip())


if __name__ == "__main__":
    main()
