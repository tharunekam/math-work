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
FULL_MODULES = {
    "SeedResidues": ["SeedResidues.pure_even", "SeedResidues.triple_next"],
    "SeedCofactorRoots": ["SeedCofactorRoots.pure_dvd", "SeedCofactorRoots.triple_dvd"],
    "SeedParities": ["SeedParities.pure_ordinary", "SeedParities.triple_ordinary"],
    "FourFactors": ["FourFactors.common_divisor_eq_one"],
    "SplitForestPartition": ["completeSupplierBound"],
    "SplitForestPrimeFactors": ["successorFactorization", "allSuppliers"],
    "SplitForestUnitary": ["unitaryOrdinaryProduct"],
    "SplitForestRootFactors": ["compositeFrom1747", "primeFactorBound"],
    "SplitForestLevel18": ["level18Triple"],
}
SEED_DIR = "verification/erdos1052/level18-seed/stage2/"
FORMAL_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
R1_DIGEST = "d32512613466869404a92c13482c3df7e30637e52f843218c38d5f8631c901d0"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--lean-bin", type=Path, default=None)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--revision", default="HEAD", help="math-work commit to replay")
    parser.add_argument("--formal", type=Path,
                        help="pinned formal-conjectures checkout with the registered R1 module built")
    args = parser.parse_args()
    repo = args.repo.resolve()
    lean_dir = args.lean_bin or Path(shutil.which("lean") or "lean").resolve().parent
    lean = str((lean_dir / "lean").resolve())
    checker = str((lean_dir / "leanchecker").resolve())

    def git(*argv):
        return subprocess.check_output(["git", "-C", repo, *argv])

    revision = git("rev-parse", "--verify", args.revision + "^{commit}").decode().strip()
    receipt = {"source_commit": revision, "harness_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               "modules": {}, "commands": []}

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
            core_env = dict(env)
            modules = dict(MODULES)
            if args.formal:
                formal = args.formal.resolve()
                packages = formal / ".lake/packages"
                for project, folder, expected in [
                    ("formal_conjectures", formal, FORMAL_COMMIT),
                    ("mathlib", packages / "mathlib", MATHLIB_COMMIT),
                ]:
                    actual = run(["git", "-C", str(folder), "rev-parse", "HEAD"], build, env).strip()
                    if actual != expected:
                        raise RuntimeError(f"{project} is {actual}, expected {expected}")
                    receipt[project] = actual
                r1 = Path("OMAReductions") / "R_Erdos1052_erdos_1052_R1"
                source = (formal / r1).with_suffix(".lean")
                digest = hashlib.sha256(source.read_bytes()).hexdigest()
                if digest != R1_DIGEST:
                    raise RuntimeError(f"Unexpected registered R1 source: {digest}")
                imports = formal / ".lake/build/lib/lean"
                artifact = (imports / r1).with_suffix(".olean")
                receipt["registered_R1"] = {"source_sha256": digest,
                                            "olean_sha256": hashlib.sha256(artifact.read_bytes()).hexdigest()}
                paths = [build, imports, *sorted(packages.glob("*/.lake/build/lib/lean"))]
                env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
                modules.update(FULL_MODULES)
            version = run([lean, "--version"], build, env)
            if not re.search(r"version 4\.33\.1\b", version):
                raise RuntimeError(f"Expected Lean 4.33.1, got {version.strip()}")
            for module, names in modules.items():
                check_env = env if module in {
                    "SplitForestPrimeFactors", "SplitForestUnitary", "SplitForestRootFactors",
                    "SplitForestLevel18",
                } else core_env
                forest = module.startswith("SplitForest")
                path = ("lemmas/" if forest else SEED_DIR) + module + ".lean"
                data = git("show", f"{revision}:{path}")
                sha = git("rev-parse", f"{revision}:{path}").decode().strip()
                (build / (module + ".lean")).write_bytes(data)
                receipt["modules"][module] = {"path": path, "git_blob": sha,
                                              "sha256": hashlib.sha256(data).hexdigest()}
                run([lean, "-j1", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"], build, check_env)
                obj = build / (module + ".olean")
                receipt["modules"][module]["olean_sha256"] = hashlib.sha256(obj.read_bytes()).hexdigest()
                run([checker, "-v", module], build, check_env)
                targets = ["Erdos1052.SplitForestDyadic." + n if forest else n for n in names]
                audit = f"import {module}\n\n/-! # Axiom audit for {module} -/\n\n"
                audit += "".join(f"#print axioms {n}\n" for n in targets)
                filename = module + "Audit.lean"
                (build / filename).write_text(audit)
                stdout = run([lean, "-j1", "-DwarningAsError=true", filename], build, check_env)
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
                receipt["modules"][module]["verified"] = True
                if args.output:
                    args.output.write_text(json.dumps(receipt, indent=2) + "\n")
            receipt["verified"] = True
    finally:
        if args.output:
            args.output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"Verified {len(modules)} modules at {revision}.")


if __name__ == "__main__":
    main()
