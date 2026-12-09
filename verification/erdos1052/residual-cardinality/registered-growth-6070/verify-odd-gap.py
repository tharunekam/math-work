"""Run inside 'lake env' of Mathlib 0df444a3, with the math-work checkout as argv[1]."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MODULES = [
    "ResidualOddExponentSieve6070",
    "ResidualOddChains6070",
    "ResidualOddFurther6070",
    "ResidualOddTableCases6070",
    "ResidualOddExactSupports6070",
    "ResidualOddComplete6070",
    "SevenBudget",
    "DyadicSupportBudget",
    "ResidualSevenRatio6070",
    "ResidualThirteenRatio6070",
    "ResidualOuterSupport6070",
    "ResidualEulerExtremum6070",
    "ResidualNineteenOuter6070",
    "ResidualOddGap6070",
]
TARGET = "ResidualOddGap6070.registered_odd_gt_127"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    if len(sys.argv) != 2:
        raise SystemExit("Usage: lake env python3 verify-odd-gap.py /path/to/math-work")
    repo = Path(sys.argv[1]).resolve()
    pin = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if pin != MATHLIB or LEAN not in version:
        raise SystemExit(f"Expected Mathlib {MATHLIB} and Lean {LEAN}; found {pin} and {version}")
    entries = []
    with tempfile.TemporaryDirectory(prefix="erdos1052-odd-gap-") as tmp:
        stage = Path(tmp)
        env = os.environ.copy()
        paths = [str(Path(part).resolve()) for part in env.get("LEAN_PATH", "").split(os.pathsep) if part]
        env["LEAN_PATH"] = os.pathsep.join([str(stage), *paths])
        for name in MODULES:
            source = stage / f"{name}.lean"
            obj = stage / f"{name}.olean"
            shutil.copyfile(repo / "lemmas" / source.name, source)
            compile_cmd = ["lean", "-j1", "-DwarningAsError=true", "-o", obj.name, source.name]
            compiled = subprocess.run(compile_cmd, cwd=stage, env=env, capture_output=True, text=True)
            if compiled.returncode or compiled.stdout or compiled.stderr:
                raise RuntimeError(f"{name}: {compiled.returncode} {compiled.stdout} {compiled.stderr}")
            kernel_cmd = ["leanchecker", "--verbose", name]
            kernel = subprocess.run(kernel_cmd, cwd=stage, env=env, capture_output=True, text=True, check=True)
            entries.append(dict(module=name, source_sha256=digest(source), object_sha256=digest(obj),
                                compile=compile_cmd, kernel=kernel_cmd, stdout=kernel.stdout, stderr=kernel.stderr))
        audit = stage / "GapAudit.lean"
        audit.write_text(f"import ResidualOddGap6070\n#print axioms {TARGET}\n", encoding="utf-8")
        checked = subprocess.run(["lean", "-j1", "-DwarningAsError=true", audit.name], cwd=stage,
                                 env=env, text=True, capture_output=True, check=True)
        if checked.stderr or checked.stdout.strip() != f"'{TARGET}' depends on axioms: [propext, Classical.choice, Quot.sound]":
            raise RuntimeError(checked.stdout + checked.stderr)
        print(json.dumps(dict(mathlib=pin, lean=version, target=TARGET, axioms=checked.stdout.strip(),
                              modules=entries), indent=2))


if __name__ == "__main__":
    main()
