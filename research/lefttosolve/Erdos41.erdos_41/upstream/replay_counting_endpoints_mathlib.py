"""Replay the B3-independent positive-count statements against genuine pinned Mathlib.

Run within the formal-conjectures Lake environment. The first argument is the
worker problem directory; the second is an empty build directory. Use
--prepare-only to emit sources for a separately authenticated --setup runtime.
"""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess

SOURCE_SHA256 = "951de8cb88c44de39464156306c66a7f0879f5b4b2bd0b47a535c2917f6029db"
NAMESPACE = "Erdos41.LastCountThreshold."
REAL_MARKER = "/-- The exact real liminf"
PRINTS = ["original_inverse", "original_window", "original_window_all"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def prepare(problem, output):
    source = (problem / "upstream/LastCountThresholdUpstream.lean").read_text()
    if sha(source.encode()) != SOURCE_SHA256:
        raise ValueError("The upstream wrapper does not match the audited immutable input")
    numeric, separator, after = source.partition(REAL_MARKER)
    if not separator:
        raise ValueError("The physical-limit declaration is missing")
    numeric = numeric.replace(
        "public import FormalConjectures.ErdosProblems.«41»", "public import Mathlib.Data.Set.Card")
    numeric = "\n".join(line for line in numeric.splitlines() if line not in {
        "public import Mathlib.Analysis.SpecialFunctions.Pow.Real", "public import Mathlib.Order.LiminfLimsup"
    })+"\n"
    numeric = numeric.replace("open Filter Set", "open Set")
    numeric += "end Erdos41.LastCountThreshold\n"
    numeric += "".join("#print axioms "+NAMESPACE+name+"\n" for name in PRINTS)
    end = after.index("theorem root_iff_last_positive")
    header = """module
prelude
public import OriginalCountWindows
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Nat.Nth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup

@[expose] public section
namespace Erdos41.LastCountThreshold
open Filter Set

"""
    real = header + REAL_MARKER + after[:end] + "end Erdos41.LastCountThreshold\n"
    real += "#print axioms "+NAMESPACE+"original_liminf\n"
    output.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(problem / "finite-packing/LastCountThreshold.lean", output / "LastCountThreshold.lean")
    (output / "OriginalCountWindows.lean").write_text(numeric)
    (output / "LastPositiveCount.lean").write_text(real)
    return {"LastCountThreshold": [], "OriginalCountWindows": PRINTS, "LastPositiveCount": ["original_liminf"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--prepare-only", action="store_true")
    parser.add_argument("--numeric-only", action="store_true", help="Check the three natural counting declarations")
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    output = args.output.resolve()
    modules = prepare(args.problem.resolve(), output)
    if args.numeric_only:
        modules.pop("LastPositiveCount")
    if args.prepare_only:
        return
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("Use the pinned Lean executable")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(output), env.get("LEAN_PATH", "")])
    for name, declarations in modules.items():
        obj = output / (name+".olean")
        obj.unlink(missing_ok=True)
        cmd = [args.lean, "-j1", "-DwarningAsError=true", "-o", obj.name, name+".lean"]
        proc = subprocess.run(cmd, cwd=output, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        print(proc.stdout, end="")
        if proc.returncode or not obj.is_file() or not obj.stat().st_size or "sorryAx" in proc.stdout:
            raise SystemExit(proc.returncode or 1)
        for declaration in declarations:
            target = "'"+NAMESPACE+declaration+"' depends on axioms:"
            lines = [l for l in proc.stdout.splitlines() if l.startswith(target)]
            if len(lines) != 1:
                raise RuntimeError("Missing axiom audit for "+declaration)
            axioms = {a.strip() for a in lines[0].split("[", 1)[1].rstrip("]").split(",")}
            if not axioms <= ALLOWED:
                raise RuntimeError("Unexpected axioms for "+declaration)


if __name__ == "__main__":
    main()
