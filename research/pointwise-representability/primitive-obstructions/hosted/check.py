"""Hosted source, kernel, signature, and axiom replay for one fixed candidate."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

FORMAL_REV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_REV = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
SOURCE_PATH = Path("research/pointwise-representability/primitive-obstructions/mathlib-candidate/SunPrimitiveObstructions.lean")
SOURCE_SHA = "30d0ed77b4336aaeec12d4a3d037b4b4029309481d30a504430a72dd16b7c613"
SOURCE_BLOB = "6ff6a2e307ef359c34235a6b0731ae828a24947b"
MODULE = "lemmas.SunPrimitiveObstructions"
DECLARATIONS = ["Norm", "Obstructs", "companion", "norm_iff_small"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = """import lemmas.SunPrimitiveObstructions
open SunPrimitiveObstructions
example {n : ℕ} : (∃ x y : ℕ, n=x^2+y^2) ↔
    ∀ q ∈ n.primeFactors, q%4=3 → Even (padicValNat q n) := Nat.eq_sq_add_sq_iff
example {r : ℕ} (hr : r%4=1) :
    Norm r ↔ ∀ p, p*p<r → ¬ Obstructs p r := norm_iff_small hr
""" + "".join("#print axioms SunPrimitiveObstructions." + name + "\n" for name in DECLARATIONS)


def require(test, message):
    if not test:
        raise ValueError(message)


def validate_axioms(text):
    result = {}
    for name in DECLARATIONS:
        label = "SunPrimitiveObstructions." + name
        pattern = "^'" + re.escape(label) + r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$"
        matches = list(re.finditer(pattern, text, re.MULTILINE))
        require(len(matches) == 1, "Missing or ambiguous axiom output for " + label)
        axioms = {a.strip() for a in (matches[0].group(1) or "").split(",") if a.strip()}
        require(axioms <= ALLOWED, f"Unexpected axioms for {label}: {sorted(axioms - ALLOWED)}")
        result[label] = sorted(axioms)
    return result


def main():
    root = Path(os.environ["GITHUB_WORKSPACE"])
    formal, evidence, out = root / "formal", root / "evidence", root / "results"
    out.mkdir(exist_ok=True)
    receipt = {"status": "failed", "evidence_commit": os.environ["GITHUB_SHA"],
               "workflow_run": os.environ["GITHUB_RUN_ID"], "attempt": os.environ["GITHUB_RUN_ATTEMPT"],
               "source": str(SOURCE_PATH), "commands": []}
    phase = "verify inputs"

    def run(name, args, env=None):
        cmd = [str(arg) for arg in args]
        log = out / (name + ".log")
        with log.open("w") as stream:
            proc = subprocess.run(cmd, cwd=formal, env=env, stdout=stream, stderr=subprocess.STDOUT)
        receipt["commands"].append({"name": name, "argv": cmd, "cwd": str(formal),
                                    "exit_code": proc.returncode, "log": log.name})
        if proc.returncode:
            print(log.read_text(errors="replace")[-7000:], flush=True)
            raise RuntimeError(f"{name} exited {proc.returncode}")
        return log.read_text(errors="replace").strip()

    try:
        git_head = lambda path: subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
        require(git_head(evidence) == receipt["evidence_commit"], "Evidence checkout mismatch")
        receipt["formal_revision"] = git_head(formal)
        require(receipt["formal_revision"] == FORMAL_REV, "Formal Conjectures revision mismatch")
        data = (evidence / SOURCE_PATH).read_bytes()
        receipt["source_sha256"] = hashlib.sha256(data).hexdigest()
        receipt["source_git_blob"] = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        require(receipt["source_sha256"] == SOURCE_SHA and receipt["source_git_blob"] == SOURCE_BLOB,
                "The candidate bytes differ from the pinned source")
        (out / SOURCE_PATH.name).write_bytes(data)
        manifest = json.loads((formal / "lake-manifest.json").read_text())
        phase = "restore pinned cache"
        receipt["lean"] = run("lean-version", ["lean", "--version"])
        require("version 4.33.1," in receipt["lean"] and LEAN_REV in receipt["lean"], "Lean version mismatch")
        run("cache", ["lake", "exe", "cache", "get", "Mathlib.NumberTheory.SumTwoSquares"])
        observed = {p["name"]: git_head(formal / ".lake/packages" / p["name"]) for p in manifest["packages"]}
        require(all(observed[p["name"]] == p["rev"] for p in manifest["packages"]), "Lake dependency pin mismatch")
        receipt["package_revisions"] = observed
        require(observed["mathlib"] == MATHLIB_REV, "Mathlib revision mismatch")
        cached = formal / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/SumTwoSquares.olean"
        require(cached.is_file(), "SumTwoSquares cached object missing")
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as tmp:
            stage = Path(tmp)
            source = stage / "lemmas" / SOURCE_PATH.name
            source.parent.mkdir()
            source.write_bytes(data)
            audit = stage / "Audit.lean"
            audit.write_text(AUDIT)
            shutil.copyfile(audit, out / audit.name)
            phase = "compile candidate"
            keys = ["PATH", "LD_LIBRARY_PATH", "LEAN_SYSROOT", "LEAN_SRC_PATH", "LEAN_PATH"]
            extract = "import json,os; print(json.dumps({k:os.environ[k] for k in " + repr(keys) + " if k in os.environ}))"
            environment_log = run("lake-environment", ["lake", "env", "python3", "-c", extract])
            env = {**os.environ, **json.loads(environment_log.splitlines()[-1]), "LEAN_NUM_THREADS": "1"}
            env["LEAN_PATH"] = str(stage) + os.pathsep + env["LEAN_PATH"]
            native = Path(run("lean-path", ["elan", "which", "lean"]).splitlines()[-1]).parent
            flags = ["-j1", "-DwarningAsError=true", "-R", stage]
            run("compile", [native / "lean", *flags, "-o", source.with_suffix(".olean"), source], env)
            phase = "kernel replay"
            replay = run("kernel", [native / "leanchecker", "-v", MODULE], env)
            require("replaying " + MODULE in replay, "Target missing from the kernel replay log")
            phase = "verify signatures and axioms"
            output = run("signature-and-axioms", [native / "lean", *flags, audit], env)
            receipt["axioms"] = validate_axioms(output)
        receipt["status"] = "passed"
    except Exception as error:
        receipt["failed_phase"] = phase
        receipt["error"] = str(error)
        print(f"{phase}: {error}", file=sys.stderr)
    finally:
        (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    return 0 if receipt["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
