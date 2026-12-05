"""Rebuild the four finite-arithmetic modules and audit the nine new theorems."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--receipt", type=Path, required=True)
    args = parser.parse_args()
    executable = shutil.which(args.lean)
    if executable is None:
        raise SystemExit("Lean executable unavailable")
    lean = str(Path(executable).resolve())
    compiler = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.33.1," not in compiler or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in compiler:
        raise SystemExit(f"Unexpected compiler: {compiler}")
    targets = {
        "FieldWindowCore": [],
        "ProjectiveFieldBarrier": ["prime_power_gap", "field_range", "uncovered",
                                   "projective_uncovered", "projective_intersection"],
        "CyclicRingLift": ["lift_rectangle", "dense_composite", "dense_obstruction"],
        "CyclicScheduledBarrier": ["uncovered"],
    }
    allow = {"propext", "Classical.choice", "Quot.sound"}
    receipt = {"lean": compiler, "source_sha256": {}, "steps": []}
    with TemporaryDirectory(dir=here) as tmp:
        work = Path(tmp)
        env = {**os.environ, "LEAN_PATH": str(work)}

        def check(arguments, required):
            proc = subprocess.run([lean, "-j1", *arguments], cwd=work, env=env,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            log = proc.stdout.decode()
            print(log, end="", flush=True)
            matches = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
            declarations = {name: [a.strip() for a in axioms.split(",")] for name, axioms in matches}
            if (proc.returncode or re.search(r"\bsorryAx\b|: (?:warning|error):", log)
                    or set(required) - declarations.keys()
                    or any(set(data) - allow for data in declarations.values())):
                raise SystemExit(f"Failed Lean verification: {' '.join(arguments)}")
            receipt["steps"].append({"command": ["lean", "-j1", *arguments],
                                     "exit": proc.returncode, "stdout": log,
                                     "stdout_sha256": sha256(proc.stdout).hexdigest()})

        names = []
        for module, symbols in targets.items():
            src = ((here.parent / "turan") if module == "FieldWindowCore" else here) / f"{module}.lean"
            content = src.read_bytes()
            if re.search(rb"\b(?:sorry|admit|axiom)\b", content):
                raise SystemExit(f"Unexpected proof placeholder or axiom in {src}")
            (work / src.name).write_bytes(content)
            receipt["source_sha256"][src.name] = sha256(content).hexdigest()
            expected = [f"Ramsey552.{module}.{name}" for name in symbols]
            names.extend(expected)
            olean = f"{module}.olean"
            check(["-o", olean, src.name], expected)
            if (work / olean).stat().st_size == 0:
                raise SystemExit(f"Empty object: {olean}")
        probe = "import CyclicScheduledBarrier\n" + "".join(f"#print axioms {n}\n" for n in names)
        (work / "Reimport.lean").write_text(probe)
        check(["Reimport.lean"], names)
        receipt["reimport_source"] = probe
    args.receipt.write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
