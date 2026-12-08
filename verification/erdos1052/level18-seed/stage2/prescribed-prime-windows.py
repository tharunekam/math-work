"""Compile the five prescribed-prime sources and preserve native verification evidence."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

EXPECTED = {
    "SeedResidues": "aca9c302ac6bb4021d697bbcf525be90e570bf3b9a83e9754c37fe10ca1a14ee",
    "SeedExponent": "b43c57a3c091fc5a75c6e2cb7f02fee248c2614cf45992a3e5a71f39455f5144",
    "SeedOrder": "91fb9269d5c499a96909d4d4a9608b738ea1fd239e2a741ae9b191439612caac",
    "NonDonorCore": "3ef1a5f4c97f61bd1a7f7949150a5e62042cacae3c9b05ed7382c95caf9a760c",
    "NonDonorPrime": "3356b33f8b2436fd2e7b5d4c73cc8219c06f21ef4b8fa69438378ee78eee9e7c",
}
THEOREMS = ("base_nonsquare", "prime_nonsquare_mod53", "successor_not_dvd", "valuation_zero")
EXPECTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
FORMAL_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    source, out = map(lambda p: Path(p).resolve(), sys.argv[1:])
    formal = Path.cwd()
    lean = Path(os.environ["NATIVE_LEAN"]).resolve()
    checker = lean.with_name("leanchecker" + lean.suffix)
    out.mkdir(parents=True, exist_ok=True)
    work = out / "inputs"
    objects = out / "objects"
    logs = out / "logs"
    for directory in (work, objects, logs):
        directory.mkdir(exist_ok=True)
    env = dict(os.environ)
    lake_paths = [str(Path(entry).resolve()) for entry in env["LEAN_PATH"].split(os.pathsep) if entry]
    env["LEAN_PATH"] = os.pathsep.join([str(objects), *lake_paths])
    report = {"source_commit": env.get("GITHUB_SHA"), "run": env.get("GITHUB_RUN_ID"),
              "runner": env.get("RUNNER_OS"), "checks": [], "sources": {},
              "lean_commit": LEAN_COMMIT, "mathlib_commit": MATHLIB_COMMIT,
              "formal_commit": FORMAL_COMMIT, "success": False}

    def save():
        (out / "verdict.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    def run(label, cmd, cwd=work):
        started = time.monotonic()
        proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (logs / (label + ".log")).write_bytes(proc.stdout)
        report["checks"].append({"name": label, "argv": [str(x) for x in cmd],
                                 "exit": proc.returncode, "seconds": round(time.monotonic() - started, 2),
                                 "log_sha256": sha256(proc.stdout).hexdigest()})
        save()
        output = proc.stdout.decode("utf-8", errors="replace")
        print(label, "exit", proc.returncode, flush=True)
        if output:
            print(output, flush=True)
        if proc.returncode:
            raise RuntimeError(f"{label} failed with exit {proc.returncode}")
        return output.strip()

    save()
    try:
        if LEAN_COMMIT not in run("version", [lean, "--version"]):
            raise ValueError("Lean commit mismatch")
        if run("formal", ["git", "rev-parse", "HEAD"], formal) != FORMAL_COMMIT:
            raise ValueError("formal-conjectures commit mismatch")
        if run("mathlib", ["git", "rev-parse", "HEAD"], formal / ".lake/packages/mathlib") != MATHLIB_COMMIT:
            raise ValueError("Mathlib commit mismatch")
        if not checker.is_file():
            raise FileNotFoundError(checker)
        for module, expected in EXPECTED.items():
            name = module + ".lean"
            target = work / name
            shutil.copyfile(source / name, target)
            actual = digest(target)
            report["sources"][name] = actual
            if actual != expected:
                raise ValueError(f"Compiler input hash mismatch for {name}: {actual}")
        for module in EXPECTED:
            obj = objects / (module + ".olean")
            run("compile-" + module, [lean, "-j1", "-DwarningAsError=true", "-o", obj, module + ".lean"])
            report.setdefault("oleans", {})[obj.name] = digest(obj)
        run("kernel-NonDonorPrime", [checker, "NonDonorPrime"])
        audit = work / "PrimeAudit.lean"
        audit.write_text("import NonDonorPrime\n" +
                         "".join(f"#print axioms NonDonorPrime.{name}\n" for name in THEOREMS),
                         encoding="utf-8")
        raw = run("prime-axioms", [lean, "-j1", "-DwarningAsError=true", audit.name])
        axioms = {}
        for line in raw.splitlines():
            m = re.fullmatch(r"'NonDonorPrime\.([a-z_0-9]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", line)
            if not m or m[1] in axioms:
                raise ValueError(f"Unexpected axiom report: {line!r}")
            axioms[m[1]] = m[2].split(", ") if m[2] else []
        report["axioms"] = axioms
        if set(axioms) != set(THEOREMS) or any(set(ax) - EXPECTED_AXIOMS for ax in axioms.values()):
            raise ValueError(f"Unexpected named theorems or axioms: {axioms}")
        report["success"] = True
    except Exception as error:
        report["error"] = str(error)
        raise
    finally:
        save()


if __name__ == "__main__":
    main()
