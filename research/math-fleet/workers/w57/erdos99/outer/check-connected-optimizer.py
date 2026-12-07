#!/usr/bin/env python3
"""Replay the exact W57 research reduction inside the three Actions checkouts."""
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import time
import traceback

RPATH = Path("research/math-fleet/workers/w57/erdos99/outer")
TARGET = "W57ConnectedOptimizer"
PREFIX = "W57.ActiveConnectivity."
DECLARATIONS = [PREFIX + name for name in (
    "connected_of_diameter_unit_path", "connected_completion_of_contactMinimal",
    "exists_connected_optimizer", "no_connected_counterexamples_iff",
)]
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
LEAN_ARCHIVE = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
LAKE_MANIFEST = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
STATEMENT = "FormalConjectures/ErdosProblems/99.lean"
ALLOWED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]

# Each interface is stated independently. The last one also tests definitional
# equality to the complete iff, referring only to the type of the open conjecture.
CONTRACTS = """import W57ConnectedOptimizer
import Lean

open Set Metric EuclideanGeometry Filter W57.ActiveConnectivity
open scoped Classical

example {ι : Type*} [Fintype ι] {P : ι → ℂ} {D : ℝ}
    (hM : TriangleFreeMaximal P D) {a d : ι} (had : UnitReach P a d)
    (hd : dist (P a) (P d) = D) (hD : 0 < D) : ∀ i j, UnitReach P i j :=
  connected_of_diameter_unit_path hM had hd hD

example {n : ℕ} {A : Finset ℝ²} (hA : E99.ContactMinimal.IsContactMinimal n A) :
    ∃ (B : Finset ℝ²) (Q : A → ℂ),
      B = Finset.univ.image (fun i => Complex.orthonormalBasisOneI.repr (Q i)) ∧
      E99.ContactMinimal.TriangleFreeMinimizer n B ∧ diam (B : Set ℝ²) = diam (A : Set ℝ²) ∧
      TriangleFreeMaximal Q (diam (B : Set ℝ²)) ∧
      KeepsUnitVectors (fun i : A => Complex.orthonormalBasisOneI.repr.symm i.val) Q ∧
      (∃ v : ℂ, ∀ i : A, i.val ∈ E99.Skeleton.skeleton A →
        Q i = Complex.orthonormalBasisOneI.repr.symm i.val + v) ∧
      (∀ i j, UnitReach Q i j) ∧ (Erdos99.contactGraph B).Connected :=
  connected_completion_of_contactMinimal hA

example {n : ℕ} (h : ∃ A : Finset ℝ², E99.ContactMinimal.TriangleFreeMinimizer n A) :
    ∃ B : Finset ℝ², E99.ContactMinimal.TriangleFreeMinimizer n B ∧
      (Erdos99.contactGraph B).Connected :=
  exists_connected_optimizer h

example : (type_of% @W57.ActiveConnectivity.no_connected_counterexamples_iff) =
    ((∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², E99.ContactMinimal.TriangleFreeMinimizer n A →
      ¬ (Erdos99.contactGraph A).Connected) ↔ type_of% @Erdos99.erdos_99) := rfl
"""

def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(file):
    with file.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def equal(actual, expected, item):
    require(actual == expected, f"{item}: expected {expected!r}, got {actual!r}")


def stage_modules(manifest, repos, stage):
    equal(manifest["target"], TARGET, "target module")
    equal(manifest["declarations"], DECLARATIONS, "exported theorems")
    rows = manifest["modules_in_build_order"]
    local_deps = {}
    for row in rows:
        name, repo, path = row["name"], row["repository"], Path(row["path"])
        require(re.fullmatch(r"[A-Z]\w*(?:\.[A-Z]\w*)*", name), f"invalid module {name}")
        require(name not in local_deps, f"duplicate module {name}")
        relative = Path(*name.split(".")).with_suffix(".lean")
        expected_path = RPATH / relative if repo == "worker" else Path("SRC") / relative
        equal(path, expected_path, f"{name} source path")
        source = repos[repo] / path
        data = source.read_bytes()
        blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        equal(blob, row["git_blob"], f"{name} Git blob")
        equal(sha256(source), row["sha256"], f"{name} SHA-256")
        imports = [part for line in data.decode().splitlines() if line.startswith("import ")
                   for part in line.split()[1:]]
        equal(imports, row["imports"], f"{name} imports")
        deps = {part for part in imports if part != "Mathlib" and
                not part.startswith(("Mathlib.", "FormalConjectures."))}
        require(deps <= local_deps.keys(), f"{name}: missing/out-of-order imports {deps - local_deps.keys()}")
        local_deps[name] = deps
        dest = stage / relative
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    pending, seen = [TARGET], set()
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(local_deps[name])
    equal(seen, set(local_deps), "transitive module closure")
    return rows


def audit_source(rows):
    modules = [r["name"] for r in rows if r["repository"] == "worker"]
    module_names = ", ".join("`" + n for n in modules)
    theorem_names = ", ".join("`" + n for n in DECLARATIONS)
    return CONTRACTS + f"""
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for modName in #[{module_names}] do
    let some idx := env.getModuleIdx? modName | throwError "missing worker module {{modName}}"
    let mut count := 0
    for ci in env.header.moduleData[idx]!.constants do
      if ci matches .axiomInfo _ then throwError "declared axiom {{ci.name}}"
      let axs ← Lean.collectAxioms ci.name
      for ax in axs do
        unless allowed.contains ax do throwError "{{ci.name}} depends on {{ax}}"
      if ci.isTheorem then count := count + 1
    logInfo m!"audited {{modName}} ({{count}} theorems)"
  let some target := env.getModuleIdx? `W57ConnectedOptimizer | throwError "missing target module"
  for decl in #[{theorem_names}] do
    unless env.header.moduleData[target]!.constants.any (fun ci => ci.name == decl && ci.isTheorem) do
      throwError "target module did not declare theorem {{decl}}"
    let axs ← Lean.collectAxioms decl
    logInfo m!"verified {{decl}} with axioms {{axs}}"
"""


def verify(root, temp, out, receipt):
    def run(args, cwd, capture=False):
        args = [str(a) for a in args]
        print(f"\n$ (cd {shlex.quote(str(cwd))} && {shlex.join(args)})", flush=True)
        record = {"cwd": str(cwd), "command": args}
        receipt["commands"].append(record)
        start = time.monotonic()
        process = subprocess.run(args, cwd=cwd, env=env, text=True,
                                 stdout=subprocess.PIPE if capture else None)
        record.update(exit_code=process.returncode, seconds=round(time.monotonic() - start, 2))
        if capture:
            print(process.stdout, end="", flush=True)
        process.check_returncode()
        return process.stdout.strip() if capture else None

    env = os.environ.copy()
    repos = {"worker": root / "evidence", "prior": root / "prior"}
    formal = root / "formal"
    stage = temp / "w57-connected-modules"
    stage.mkdir()
    manifest_file = repos["worker"] / RPATH / "W57ConnectedDependencies.json"
    manifest = json.loads(manifest_file.read_text())
    shutil.copy2(manifest_file, out)
    receipt["manifest_sha256"] = sha256(manifest_file)
    refs = manifest["repositories"]
    keys = [("worker", repos["worker"], env["GITHUB_SHA"]),
            ("prior", repos["prior"], refs["prior"]["commit"]),
            ("statement", formal, refs["statement"]["commit"])]
    for name, source, expected in keys:
        oid = run(["git", "rev-parse", "HEAD"], source, capture=True)
        equal(oid, expected, f"{name} checkout")
        receipt["checkouts"][name] = oid
    equal(refs["statement"]["path"], STATEMENT, "statement path")
    equal(refs["statement"]["lake_manifest_sha256"], LAKE_MANIFEST, "Lake manifest pin")
    equal(sha256(formal / "lake-manifest.json"), LAKE_MANIFEST, "Lake manifest SHA-256")
    equal(refs["mathlib"]["commit"], MATHLIB, "Mathlib manifest pin")
    equal(manifest["lean"], {"toolchain": "leanprover/lean4:v4.33.1", "commit": LEAN_COMMIT,
                             "linux_release_sha256": LEAN_ARCHIVE}, "Lean pins")
    equal((formal / "lean-toolchain").read_text().strip(), manifest["lean"]["toolchain"], "toolchain")
    receipt["statement_blob"] = run(["git", "rev-parse", "HEAD:" + STATEMENT], formal, capture=True)
    equal(run(["git", "hash-object", STATEMENT], formal, capture=True), receipt["statement_blob"],
          "statement source blob")
    receipt["statement_sha256"] = sha256(formal / STATEMENT)
    rows = stage_modules(manifest, repos, stage)
    source_out = out / "inputs"
    shutil.copytree(stage, source_out)
    shutil.copy2(formal / STATEMENT, source_out / "Erdos99-source.lean")
    audit = "W57ConnectedAudit"
    (stage / (audit + ".lean")).write_text(audit_source(rows))
    shutil.copy2(stage / (audit + ".lean"), out)

    archive = temp / "lean-4.33.1-linux.tar.zst"
    run(["curl", "-fsSL", "--retry", "3", "-o", archive,
         "https://github.com/leanprover/lean4/releases/download/v4.33.1/" + archive.name], temp)
    equal(sha256(archive), LEAN_ARCHIVE, "native Lean release SHA-256")
    run(["tar", "--zstd", "-xf", archive, "-C", temp], temp)
    archive.unlink()
    env["PATH"] = str(temp / "lean-4.33.1-linux/bin") + os.pathsep + env["PATH"]
    receipt["lean_version"] = run(["lean", "--version"], formal, capture=True)
    require(LEAN_COMMIT in receipt["lean_version"] and "version 4.33.1," in receipt["lean_version"],
            "native Lean compiler/version mismatch")
    packages = json.loads((formal / "lake-manifest.json").read_text())["packages"]
    equal([p["rev"] for p in packages if p["name"] == "mathlib"], [MATHLIB], "Mathlib Lake lock")
    run(["lake", "exe", "cache", "get"], formal)
    for p in packages:
        equal(run(["git", "rev-parse", "HEAD"], formal / ".lake/packages" / p["name"], capture=True),
              p["rev"], f"Lake package {p['name']}")
    receipt["lake_packages"] = {p["name"]: p["rev"] for p in packages}
    run(["lake", "build", STATEMENT], formal)
    lean_path = run(["lake", "env", "python3", "-c", "import os; print(os.pathsep.join("
                     "os.path.abspath(p) for p in os.environ['LEAN_PATH'].split(os.pathsep)))"],
                    formal, capture=True)
    env["LEAN_PATH"] = str(stage) + os.pathsep + lean_path
    for name in [r["name"] for r in rows] + [audit]:
        path = name.replace(".", "/")
        run(["lean", "--root=.", "-o", path + ".olean", path + ".lean"], stage)
        run(["leanchecker", name], stage)
        receipt["kernel_checked_modules"].append(name)
    receipt["verified_declarations"] = DECLARATIONS


def main():
    root = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
    out = root / "results"
    out.mkdir(exist_ok=True)
    receipt = {"scope": "Erdős 99 connected-optimizer research equivalence", "status": "failed",
               "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
               "worker_commit": os.environ["GITHUB_SHA"], "checkouts": {}, "commands": [],
               "kernel_checked_modules": [], "verified_declarations": [], "axiom_allowlist": ALLOWED_AXIOMS}
    try:
        verify(root, Path(os.environ["RUNNER_TEMP"]).resolve(), out, receipt)
    except Exception as exc:
        traceback.print_exc()
        receipt["error"] = str(exc)
        code = exc.returncode if isinstance(exc, subprocess.CalledProcessError) else 1
        receipt["exit_code"] = 128 - code if code < 0 else code
    else:
        receipt.update(status="passed", exit_code=0)
    (out / "native-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"Native connected-optimizer check {receipt['status']}, exit {receipt['exit_code']}.")
    return receipt["exit_code"]


if __name__ == "__main__":
    sys.exit(main())
