#!/usr/bin/env python3
"""Rebuild the examples, check their axioms, and reject two corrupted Lucas certificates."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

from generate import generate

HERE = Path(__file__).resolve().parent
WORKSPACE = Path(os.environ.get("OMA_CERT_WORKSPACE", str(HERE.parents[1]))).resolve()
RUNTIME = Path(os.environ.get("OMA_CERT_RUNTIME", str(WORKSPACE / "math-runtime/pinned-9097e2f9"))).resolve()
LOCK = Path(os.environ.get("OMA_CERT_LOCK", str(WORKSPACE / "current-math-work/runtime_lock.sh"))).resolve()
PROJECT = RUNTIME / "formal-conjectures"
PRIMES = [998244353, 1000000007, 999999999989]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def digest(data):
    return hashlib.sha256(data.encode()).hexdigest()


def main():
    examples = generate(PRIMES)
    assert (HERE / "Examples.lean").read_text() == examples
    env = {**os.environ, "PATH": str(RUNTIME / "lean-4.33.1-linux/bin") + ":" + os.environ["PATH"],
           "GIT_NO_LAZY_FETCH": "1", "GIT_ALLOW_PROTOCOL": "", "LC_ALL": "C"}
    cmd = ["bash", str(LOCK), "shared", str(RUNTIME), "--",
           "timeout", "90", "lake", "env", "lean", "-DautoImplicit=false"]
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        def check(name, source, expected):
            path = Path(tmp) / (name + ".lean")
            path.write_text(source)
            start = time.monotonic()
            result = subprocess.run(cmd + [str(path)], cwd=PROJECT, env=env,
                                    text=True, capture_output=True, timeout=125)
            seconds = round(time.monotonic() - start, 3)
            output = (result.stdout + result.stderr).replace(str(path), name + ".lean").strip()
            assert result.returncode == expected, (name, result.returncode, output)
            return {"source_sha256": digest(source), "exit_code": result.returncode,
                    "seconds": seconds, "diagnostics": output}
        audit = examples + "".join(f"#print axioms LucasCertificate.prime_{p}\n" for p in PRIMES)
        positive = check("Audit", audit, 0)
        lines = positive["diagnostics"].splitlines()
        assert len(lines) == len(PRIMES), positive
        for p, line in zip(PRIMES, lines):
            prefix = f"'LucasCertificate.prime_{p}' depends on axioms: ["
            assert line.startswith(prefix) and line.endswith("]"), line
            assert set(line[len(prefix):-1].split(", ")) <= ALLOWED_AXIOMS, line
        small = generate([998244353])
        wrong_generator = small.replace("(3 : ZMod 998244353)", "(1 : ZMod 998244353)")
        assert wrong_generator != small
        bad_order = check("WrongOrder", wrong_generator, 1)
        assert "error:" in bad_order["diagnostics"]
        incomplete = small.replace("[(2, 23), (7, 1), (17, 1)]", "[(2, 22), (7, 1), (17, 1)]")
        assert incomplete != small
        bad_factor = check("WrongFactorization", incomplete, 1)
        assert "error:" in bad_factor["diagnostics"]

    manifest = json.loads((PROJECT / "lake-manifest.json").read_text())
    mathlib = next(dep["rev"] for dep in manifest["packages"] if dep["name"] == "mathlib")
    result = {"checked_utc": datetime.now(timezone.utc).isoformat(),
              "scope": "Generic primality certification for standalone sample primes.",
              "lean_toolchain": (PROJECT / "lean-toolchain").read_text().strip(),
              "mathlib_manifest_rev": mathlib, "sample_primes": PRIMES,
              "examples_sha256": digest(examples), "positive_axiom_check": positive,
              "reject_wrong_generator": bad_order, "reject_wrong_factorization": bad_factor}
    (HERE / "validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print("Accepted all three sample primes and rejected both corrupted certificates.")


if __name__ == "__main__":
    main()
