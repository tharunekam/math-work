"""Replay the three small core modules against the pinned Windows Lean kernel."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess

SOURCE = Path("work").resolve()
OUT = Path("results").resolve()
BUILD = Path(os.environ["RUNNER_TEMP"]) / "half-kernel-build"
LOADER = Path("loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py")
MODULES = ("ModThreeElementary", "Level24SeedArithmetic", "Level24PrimeHalves")
NAMES = ("covers", "halfIter_dyadic", "multiple_in_chain", "composite_by_eight",
         "surviving_seed", "six_count_bounds", "composite_half", "prime_divisor_nonone",
         "level24_residue", "component_residues")


def main():
    OUT.mkdir()
    BUILD.mkdir()
    env = {**os.environ, "LEAN_PATH": str(BUILD)}
    head = subprocess.check_output(["git", "-C", SOURCE, "rev-parse", "HEAD"], text=True).strip()
    assert head == os.environ["GITHUB_SHA"]
    report = {"head": head, "run": os.environ["GITHUB_RUN_ID"], "passed": False,
              "source_sha256": {}, "commands": []}

    def record():
        (OUT / "kernel.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    def run(*args):
        command = [str(x) for x in args]
        result = subprocess.run(command, cwd=BUILD, env=env, capture_output=True)
        row = {"argv": command, "exit": result.returncode}
        for stream in ("stdout", "stderr"):
            data = getattr(result, stream)
            (OUT / f"{len(report['commands']):02d}.{stream}").write_bytes(data)
            row[stream] = data.decode("utf-8", errors="replace")
        report["commands"].append(row)
        record()
        print(row["stdout"] + row["stderr"], flush=True)
        result.check_returncode()
        return row["stdout"]

    record()
    loader = runpy.run_path(str(LOADER))
    loader["TEMP"].mkdir(exist_ok=True)
    lean = loader["toolchain"]()
    env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
    version = run(lean, "--version")
    assert "version 4.33.1" in version and loader["KERNEL"] in version
    for module in MODULES:
        name = module + ".lean"
        content = subprocess.check_output(["git", "-C", SOURCE, "show", "HEAD:lemmas/" + name])
        report["source_sha256"][name] = hashlib.sha256(content).hexdigest()
        (BUILD / name).write_bytes(content)
        (OUT / name).write_bytes(content)
        run(lean, "-j1", "-DwarningAsError=true", "-o", module + ".olean", name)
        run(lean.parent / "leanchecker.exe", module)
    names = ["Level24PrimeHalves." + n for n in NAMES]
    audit = "import Level24PrimeHalves\n" + "".join("#print axioms " + n + "\n" for n in names)
    (BUILD / "Audit.lean").write_text(audit, encoding="utf-8")
    out = run(lean, "-j1", "-DwarningAsError=true", "Audit.lean")
    report["axioms"] = {n: loader["axioms"](out, n) for n in names}
    report["passed"] = True
    record()


if __name__ == "__main__":
    main()
