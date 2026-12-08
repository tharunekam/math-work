"""Rebuild and fresh-kernel check the ten Lean modules proving both sharp prime bounds and exact multiplier classes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time


KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MODULES = (
    "DirectReturnBounds", "EndpointSieve", "PowerResidues",
    "FiniteCapacity", "DyadicOrder", "EndpointDyadicPrimes",
    "ReturnPower", "ReturnTimes", "OrderDivisors", "SeedReturns",
)
NAMES = (
    "DirectReturnEndpoints.prime_of_dyadic", "DirectReturnEndpoints.prime18",
    "DirectReturnEndpoints.prime24", "DirectReturnEndpoints.least18",
    "DirectReturnEndpoints.least24",
    "DirectReturnSeeds.times18", "DirectReturnSeeds.times24", "DirectReturnSeeds.least18",
    "DirectReturnSeeds.least24", "DirectReturnSeeds.first18", "DirectReturnSeeds.first24",
)
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--bounds", type=Path, required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    binary = args.bin.resolve()
    report = {"session": "sess-20261208-2237-8516", "sources": {},
              "objects": {}, "commands": [], "axioms": {},
              "scope": "Endpoint primality, least congruence and seed prime, and all multiplier classes at levels 18 and 24."}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        env = {**os.environ, "PATH": str(binary) + os.pathsep + os.environ["PATH"],
               "LEAN_PATH": str(work)}
        for module in MODULES:
            filename = module + ".lean"
            source = args.bounds.resolve() if module == "DirectReturnBounds" else (root if module in MODULES[6:] else root.parent) / filename
            shutil.copyfile(source, work / filename)
            report["sources"][filename] = digest(source)

        def run(argv):
            started = time.monotonic()
            p = subprocess.run(argv, env=env, cwd=work, capture_output=True, text=True)
            report["commands"].append({"argv": argv, "exit": p.returncode,
                "stdout": p.stdout, "stderr": p.stderr, "seconds": round(time.monotonic()-started, 3)})
            if p.returncode:
                args.receipt.write_text(json.dumps(report, indent=2) + "\n")
                raise RuntimeError(f"{argv} exited {p.returncode}\n{p.stdout}{p.stderr}")
            return p.stdout + p.stderr

        version = run(["lean", "--version"]).strip()
        if "4.33.1" not in version or KERNEL not in version:
            raise RuntimeError(f"unexpected toolchain {version}")
        report["toolchain"] = version
        flags = ["-j1", "-DElab.async=false", "-DwarningAsError=true"]
        for module in MODULES:
            run(["lean", *flags, "-o", module + ".olean", module + ".lean"])
            report["objects"][module + ".olean"] = digest(work / (module + ".olean"))
        audit = "module\nprelude\npublic import SeedReturns\n\n"
        (work / "Audit.lean").write_text(audit + "".join(f"#print axioms {n}\n" for n in NAMES))
        output = run(["lean", *flags, "Audit.lean"])
        for name in NAMES:
            line = next(s for s in output.splitlines() if f"'{name}'" in s)
            if "does not depend on any axioms" in line:
                axioms = []
            else:
                if "depends on axioms: [" not in line or not line.endswith("]"):
                    raise ValueError(line)
                axioms = line.split("[", 1)[1][:-1].split(", ")
            if not set(axioms) <= ALLOWED_AXIOMS:
                raise ValueError((name, axioms))
            report["axioms"][name] = axioms
        for module in MODULES:
            output = run(["leanchecker", "--fresh", "-v", module])
            if "replaying " + module + " with --fresh" not in output:
                raise RuntimeError(output)
        report["result"] = "accepted"
        args.receipt.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
