"""Verify the W64 helper modules and, when present, the official Erdős 19 proof."""
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess

PROBLEM = "Erdos19.erdos_19"
FORMAL = Path("formal").resolve()
CANONICAL = Path("canonical").resolve()
RESULTS = Path("results").resolve()
PACKET = Path("evidence/research/lefttosolve") / PROBLEM

# collectAxioms is the kernel-dependency query used by Lean's #print axioms.
# Run it in a downstream module to inspect exactly the declarations exported by
# each compiled helper, including definitions and generated declarations.
AUDIT = """
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules : List String := MODULE_NAMES
  for mod in modules do
    let some idx := env.getModuleIdx? mod.toName | throwError "missing module {mod}"
    for (decl, declIdx) in env.const2ModIdx do
      if declIdx == idx then
        if let some info := env.find? decl then
          if info.isUnsafe then throwError "unsafe helper declaration {decl}"
        let axs ← collectAxioms decl
        logInfo m!"{decl} depends on axioms: {axs.toList}"
        for ax in axs do
          unless [`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "{decl} depends on forbidden axiom {ax}"
"""


def run(args, cwd, **kwargs):
    args = [str(arg) for arg in args]
    print("+", shlex.join(args), "in", cwd)
    result = subprocess.run(args, cwd=cwd, **kwargs)
    print("exit", result.returncode)
    result.check_returncode()


def report_source(path):
    print("sha256", hashlib.sha256(path.read_bytes()).hexdigest(), path)


def main():
    final = PACKET / "proofs" / f"{PROBLEM}.lean"
    helpers = sorted(p for p in PACKET.rglob("*.lean")
                     if p != PACKET / "Root.lean" and "proofs" not in p.relative_to(PACKET).parts)
    if not helpers and not final.exists():
        raise SystemExit("No helper or official proof file to check")

    if final.exists():
        report_source(final)
        dest = CANONICAL / "proofs" / final.name
        dest.parent.mkdir(exist_ok=True)
        shutil.copyfile(final, dest)
        verdict = RESULTS / "verdict.json"
        try:
            run(["bash", "tools/check.sh", f"proofs/{final.name}", verdict],
                CANONICAL, env={**os.environ, "OMA_FC": str(FORMAL)})
        finally:
            if verdict.is_file():
                print(verdict.read_text())
        if json.loads(verdict.read_text())["verdict"] != "accepted":
            raise SystemExit("Official checker did not accept the candidate")

    if not helpers:
        return
    source_dir = FORMAL / "W64Sources"
    modules = []
    for src in helpers:
        relative = src.relative_to(PACKET)
        module = ".".join(relative.with_suffix("").parts)
        if not all(part.isidentifier() for part in relative.with_suffix("").parts):
            raise ValueError(f"Invalid Lean module name: {relative}")
        report_source(src)
        modules.append(module)
        dest = source_dir / relative
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dest)

    # A library with explicit roots lets Lake resolve imports among the helpers.
    with (FORMAL / "lakefile.toml").open("a") as cfg:
        cfg.write('\n[[lean_lib]]\nname = "W64Research"\nsrcDir = "W64Sources"\n')
        cfg.write(f"roots = {json.dumps(modules)}\n")
        cfg.write("leanOptions = { warningAsError = true }\n")
    run(["lake", "build", "W64Research"], FORMAL)
    audit = FORMAL / "W64DependencyAudit.lean"
    imports = ["Lean.Elab.Command", "Lean.Util.CollectAxioms", *modules]
    official_source = FORMAL / "FormalConjectures" / "ErdosProblems" / "19.lean"
    header = official_source.read_text().split("-/", 1)[0] + "-/\n"
    audit.write_text(header + "".join(f"import {m}\n" for m in imports)
                     + "\n/-!\nTransitive dependency audit for the Erdős 19 research declarations.\n-/\n"
                     + AUDIT.replace("MODULE_NAMES", json.dumps(modules, ensure_ascii=False)))
    run(["lake", "env", "lean", "-DwarningAsError=true", audit.name], FORMAL)


if __name__ == "__main__":
    main()
