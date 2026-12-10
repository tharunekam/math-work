"""Replay the two sharp direct-return bounds with the pinned Windows Lean kernel."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess

ROOT = Path.cwd()
FORMAL = ROOT / "formal"
EVIDENCE = ROOT / "evidence"
FOLDER = EVIDENCE / "verification/erdos1052/direct-return-bounds/session-2237"
RESULT = ROOT / "result"
SUPPORT = Path("native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py")
FORMAL_PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
KERNEL_PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MODULES = {
    "DirectReturnBounds": (EVIDENCE / "lemmas/DirectReturnBounds.lean", "868c2bb3f48946f01359e756ae17043b311c6f0dd067d8ab236aa53bbbf164ef"),
    "DirectReturnPrimeEndpoints": (FOLDER / "DirectReturnPrimeEndpoints.lean", "e4c2f4d63e43c7b6512a2ed429850dfe4d3ce34587ced45231b099a743a52e4a"),
    "DirectReturnLeast": (FOLDER / "DirectReturnLeast.lean", "8fa9ab83892ce369f6ffefcc6c94a25298121cc856b1b691a1870792d8bf281e"),
}
DECLARATIONS = [
    "DirectReturnPrimeEndpoints.prime18", "DirectReturnPrimeEndpoints.prime24",
    "DirectReturnLeast.level18", "DirectReturnLeast.level24",
]

def head(directory):
    return subprocess.check_output(["git", "-C", directory, "rev-parse", "HEAD"], text=True).strip()

def main():
    RESULT.mkdir()
    if head(FORMAL) != FORMAL_PIN:
        raise ValueError("Formal Conjectures commit mismatch")
    expected_loader = "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
    if subprocess.check_output(["git", "hash-object", SUPPORT], text=True).strip() != expected_loader:
        raise ValueError("Toolchain loader hash mismatch")
    api = runpy.run_path(str(SUPPORT))
    api["TEMP"].mkdir(exist_ok=True)
    lean = api["toolchain"]()
    lake = lean.with_name("lake.exe")
    os.environ["PATH"] = str(lean.parent) + os.pathsep + os.environ["PATH"]
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if KERNEL_PIN not in version or "version 4.33.1" not in version:
        raise ValueError(version)

    cache_modules = ["Mathlib.NumberTheory.LucasPrimality", "Mathlib.Order.Bounds.Defs"]
    with (RESULT / "cache.log").open("wb") as log:
        subprocess.run([lake, "exe", "cache", "get", *cache_modules], cwd=FORMAL,
                       check=True, stdout=log, stderr=subprocess.STDOUT)
    if head(FORMAL / ".lake/packages/mathlib") != MATHLIB_PIN:
        raise ValueError("Mathlib commit mismatch")
    work = ROOT / "proof"
    work.mkdir()
    sources = {}
    for name, (source, expected) in MODULES.items():
        digest = hashlib.sha256(source.read_bytes()).hexdigest()
        if digest != expected:
            raise ValueError(f"Source hash mismatch for {name}: {digest}")
        shutil.copyfile(source, work / (name + ".lean"))
        sources[name] = digest
    module_path = subprocess.check_output(
        [lake, "env", "python", "-c", "import json,os; print(json.dumps(os.environ['LEAN_PATH']))"],
        cwd=FORMAL, text=True,
    )
    paths = [str((FORMAL / p).resolve()) for p in json.loads(module_path).split(os.pathsep) if p]
    env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(work), *paths])}
    receipt = {"version": version, "formal": FORMAL_PIN, "mathlib": MATHLIB_PIN,
               "research_commit": head(EVIDENCE), "sha256": sources,
               "cache_modules": cache_modules, "checks": {}, "axioms": {}}

    def save():
        (RESULT / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    def check(name, command):
        proc = subprocess.run(command, cwd=work, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (RESULT / (name + ".log")).write_text(proc.stdout, encoding="utf-8")
        receipt["checks"][name] = {"command": [str(x) for x in command], "exit_code": proc.returncode}
        save()
        print(proc.stdout, end="", flush=True)
        proc.check_returncode()
        return proc.stdout

    for module in MODULES:
        check(module, [lean, "-j1", "-DElab.async=false", "-DwarningAsError=true",
                       "-o", module + ".olean", module + ".lean"])
    for module in MODULES:
        check(module + "-kernel", [lean.with_name("leanchecker.exe"), "--fresh", "-v", module])
    (work / "Axioms.lean").write_text("import DirectReturnLeast\n" +
        "".join("#print axioms " + decl + "\n" for decl in DECLARATIONS), encoding="utf-8")
    report = check("axioms", [lean, "-j1", "-DwarningAsError=true", "Axioms.lean"])
    for decl in DECLARATIONS:
        receipt["axioms"][decl] = api["axioms"](report, decl)
    save()

if __name__ == "__main__":
    main()
