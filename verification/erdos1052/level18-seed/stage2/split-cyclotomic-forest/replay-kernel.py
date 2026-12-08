"""Replay the split forest theorems with the upstream Lean 4.33.1 toolchain."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

MODULES = {
    "SplitForestDyadic": ["deficit", "exponents"],
    "SplitForestProducts": ["leastPrimeFactorBound", "normalizedBounds"],
    "SplitForestValuations": ["splitValuations"],
    "SplitForestCancellation": ["forestCancellation", "eulerLower", "eulerUpper", "memberEuler"],
    "SplitForestAnchors": ["anchorEuler", "anchorBinary"],
    "SplitForestBound": ["fullForestBound"],
    "SplitForestReachability": [
        "OrdinaryForest.select", "OrdinaryForest.selectSubset", "OrdinaryForest.selectNodup",
        "OrdinaryForest.selectRoot", "OrdinaryForest.selectChild", "OrdinaryForest.disjointSelections",
    ],
    "SplitForestPartition": ["completeSupplierBound"],
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--lean-bin", type=Path, default=None)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    repo = args.repo.resolve()
    lean_dir = args.lean_bin or Path(shutil.which("lean") or "lean").resolve().parent
    lean = str((lean_dir / "lean").resolve())
    checker = str((lean_dir / "leanchecker").resolve())

    def git(*argv):
        return subprocess.check_output(["git", "-C", repo, *argv])

    revision = git("rev-parse", "HEAD").decode().strip()
    receipt = {"source_commit": revision, "modules": {}, "commands": []}

    def run(argv, wd, env):
        result = subprocess.run(argv, cwd=wd, env=env, capture_output=True, text=True)
        receipt["commands"].append({"argv": argv, "cwd": str(wd), "exit_status": result.returncode,
                                    "stdout": result.stdout, "stderr": result.stderr})
        if result.returncode:
            raise RuntimeError(f"{argv} exited {result.returncode}\n{result.stdout}{result.stderr}")
        return result.stdout

    try:
        with tempfile.TemporaryDirectory(prefix="forest-kernel-") as name:
            build = Path(name)
            env = {**os.environ, "LEAN_NUM_THREADS": "1", "LEAN_PATH": name,
                   "PATH": str(lean_dir) + os.pathsep + os.environ["PATH"]}
            version = run([lean, "--version"], build, env)
            if not re.search(r"version 4\.33\.1\b", version):
                raise RuntimeError(f"Expected Lean 4.33.1, got {version.strip()}")
            for module, names in MODULES.items():
                path = f"lemmas/{module}.lean"
                data = git("show", f"{revision}:{path}")
                sha = git("rev-parse", f"{revision}:{path}").decode().strip()
                (build / (module + ".lean")).write_bytes(data)
                receipt["modules"][module] = {"path": path, "git_blob": sha,
                                              "sha256": hashlib.sha256(data).hexdigest()}
                run([lean, "-j1", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"], build, env)
                run([checker, "-v", module], build, env)
                targets = ["Erdos1052.SplitForestDyadic." + n for n in names]
                audit = "import " + module + "\n" + "".join(f"#print axioms {n}\n" for n in targets)
                filename = module + "Audit.lean"
                (build / filename).write_text(audit)
                stdout = run([lean, "-j1", "-DwarningAsError=true", filename], build, env)
                lines = re.sub(r"\n[ \t]+", " ", stdout).splitlines()
                for target in targets:
                    matches = [line for line in lines if line.startswith(f"'{target}' ")]
                    if len(matches) != 1:
                        raise RuntimeError(f"Missing or ambiguous axiom audit for {target}")
                    line = matches[0]
                    if line == f"'{target}' does not depend on any axioms":
                        continue
                    m = re.fullmatch(re.escape(f"'{target}' depends on axioms: ") + r"\[([^\]]+)\]", line)
                    if not m or not set(m.group(1).split(", ")) <= ALLOWED:
                        raise RuntimeError(line)
            receipt["verified"] = True
    finally:
        if args.output:
            args.output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"Verified {len(MODULES)} modules at {revision}.")


if __name__ == "__main__":
    main()
