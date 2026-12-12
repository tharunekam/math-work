"""Replay the exact donor q=3, j=1 exclusion over genuine pinned imports.

Run from a workspace containing evidence/, checker/, and formal/ checkouts after
installing the manifest's Lean release and fetching the pinned Mathlib cache.
No theorem is replaced by an axiom, no canonical source is sliced, and the
historical checkers and proof sources are left unchanged.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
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


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
HERE = Path(__file__).resolve().parent


def digest(path: Path) -> dict:
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def utc() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def parse_axioms(output: str, names: list[str]) -> dict[str, list[str]]:
    """Read complete Lean reports, including wrapped lists, without skipping text."""
    pattern = re.compile(
        r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
        re.S,
    )
    found: dict[str, list[str]] = {}
    cursor = 0
    for match in pattern.finditer(output):
        if output[cursor:match.start()].strip():
            raise ValueError("Unparsed axiom audit text")
        if match[1] in found:
            raise ValueError("Duplicate axiom audit name: " + match[1])
        axioms = [item.strip() for item in match[2].split(",")] if match[2] else []
        if set(axioms) - ALLOWED_AXIOMS or len(axioms) != len(set(axioms)):
            raise ValueError("Unapproved or duplicate axiom: " + match[0])
        found[match[1]] = axioms
        cursor = match.end()
    if output[cursor:].strip():
        raise ValueError("Unparsed trailing axiom audit text")
    if set(found) != set(names) or list(found) != names:
        raise ValueError("Missing, unexpected, or reordered named theorem report")
    return found


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workspace", type=Path, default=Path.cwd())
    parser.add_argument("--manifest", type=Path, default=HERE / "inputs.json")
    parser.add_argument("--preflight-only", action="store_true")
    parser.add_argument("--fresh-imports", action="store_true",
                        help="Also replay every imported declaration; much slower than target-module checks")
    args = parser.parse_args()
    manifest = json.loads(args.manifest.read_text())
    root = args.workspace.resolve()
    evidence, checker, formal = (root / name for name in ("evidence", "checker", "formal"))
    results = root / "results" / "donor-three-first-7759"
    stage = root / "stage-donor-three-first-7759"
    results.mkdir(parents=True, exist_ok=True)
    stage.mkdir(parents=True, exist_ok=True)
    if any(stage.iterdir()):
        raise ValueError("A fresh empty stage is required; use a new workspace for each replay")
    receipt = {
        "session": manifest["session"],
        "status": "running",
        "kernel_mode": "fresh_all_imports" if args.fresh_imports else "each_target_module_over_genuine_imports",
        "stock_verdict": None,
        "scope": "Research-support theorem; no registered-target acceptance is asserted",
        "started_utc": utc(),
        "manifest": digest(args.manifest),
        "driver": digest(Path(__file__)),
        "commands": [],
        "sources": {},
        "objects": {},
    }
    shutil.copyfile(args.manifest, results / "inputs.json")
    shutil.copyfile(__file__, results / "verify.py")

    def save() -> None:
        temporary = results / "receipt.json.tmp"
        temporary.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        temporary.replace(results / "receipt.json")

    def archive_objects(name: str) -> None:
        files = sorted(stage.glob(name + ".olean*")) + sorted(stage.glob(name + ".ir"))
        if not files or not (stage / (name + ".olean")).is_file():
            raise ValueError("Missing freshly compiled object for " + name)
        for path in files:
            receipt.setdefault("object_files", {})[path.name] = digest(path)
            shutil.copyfile(path, results / path.name)
        save()

    def run(label: str, command: list[str], cwd: Path, env: dict | None = None,
            timeout: int = 7200) -> str:
        print(f"[{label}] {shlex.join(command)}", flush=True)
        stdout = results / f"{label}.stdout"
        stderr = results / f"{label}.stderr"
        row = {
            "label": label, "command": command, "cwd": str(cwd),
            "started_utc": utc(), "stdout": stdout.name, "stderr": stderr.name,
            "exit_code": None,
        }
        if env is not None:
            row["LEAN_PATH"] = env.get("LEAN_PATH")
        receipt["commands"].append(row)
        save()
        start = time.monotonic()
        try:
            with stdout.open("wb") as out, stderr.open("wb") as err:
                process = subprocess.run(command, cwd=cwd, env=env, stdout=out,
                                         stderr=err, timeout=timeout, check=False)
            row["exit_code"] = process.returncode
        except subprocess.TimeoutExpired:
            row["timed_out_after_seconds"] = timeout
            raise
        finally:
            row["elapsed_seconds"] = round(time.monotonic() - start, 6)
            row["finished_utc"] = utc()
            for stream in (stdout, stderr):
                if stream.exists():
                    row[stream.suffix.lstrip(".") + "_identity"] = digest(stream)
            save()
        if process.returncode != 0:
            for stream in (stdout, stderr):
                print(stream.read_text(errors="replace")[-10000:], flush=True)
            raise RuntimeError(f"{label} exited {process.returncode}")
        return stdout.read_text().strip()

    try:
        # The manifest is immutable evidence. A run never silently accepts changed
        # source bytes or a different canonical, FormalConjectures, or Mathlib pin.
        for name, directory, expected in (
            ("canonical", checker, manifest["canonical_commit"]),
            ("formal", formal, manifest["formal_commit"]),
        ):
            actual = run(f"git-{name}", ["git", "rev-parse", "HEAD"], directory, timeout=60)
            if actual != expected:
                raise ValueError(f"{name} checkout: {actual} != {expected}")
            receipt[f"{name}_commit"] = actual
        receipt["evidence_commit"] = run("git-evidence", ["git", "rev-parse", "HEAD"], evidence, timeout=60)
        if os.environ.get("GITHUB_SHA") and receipt["evidence_commit"] != os.environ["GITHUB_SHA"]:
            raise ValueError("The evidence checkout is not the workflow's exact GITHUB_SHA")
        catalog = json.loads((checker / "data/catalog.json").read_text())
        if catalog["meta"]["upstreamCommit"] != manifest["formal_commit"]:
            raise ValueError("Canonical catalog and FormalConjectures pin disagree")
        if (formal / "lean-toolchain").read_text().strip() != manifest["lean_toolchain"]:
            raise ValueError("FormalConjectures requests a different Lean toolchain")
        receipt["canonical_source_blobs"] = {}
        for index, binding in enumerate(manifest["canonical_source_blobs"]):
            actual = run("git-parent-blob-" + str(index + 1),
                         ["git", "rev-parse", "HEAD:" + binding["path"]], checker, timeout=60)
            if actual != binding["blob"]:
                raise ValueError("The registered parent/prior-helper source changed")
            receipt["canonical_source_blobs"][binding["path"]] = actual
        receipt["canonical_stager"] = digest(checker / "tools/oma_stage.lean")
        receipt["canonical_catalog"] = digest(checker / "data/catalog.json")
        shutil.copyfile(checker / "tools/oma_stage.lean", results / "oma_stage.lean")
        (results / "canonical-meta.json").write_text(json.dumps(catalog["meta"], sort_keys=True, indent=2) + "\n")

        for module in manifest["modules"]:
            path = evidence / module["path"]
            identity = digest(path)
            if identity["sha256"] != module["sha256"]:
                raise ValueError(f"Changed source: {module['path']}")
            # Public source names are checked before the explicitly named audit.
            if "theorems" in module:
                actual = re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_']+)", path.read_text(), re.M)
                expected = [name.rsplit(".", 1)[-1] for name in module["theorems"]]
                if sorted(actual) != sorted(expected):
                    raise ValueError(f"Public theorem inventory changed: {module['name']}")
            receipt["sources"][module["path"]] = identity
            shutil.copyfile(path, stage / (module["name"] + ".lean"))
            shutil.copyfile(path, results / (module["name"] + ".lean"))
        signature = args.manifest.parent / "Signatures7759.lean"
        if digest(signature)["sha256"] != manifest["signature_sha256"]:
            raise ValueError("The expected signature checks have changed")
        receipt["signatures"] = digest(signature)
        shutil.copyfile(signature, stage / signature.name)
        shutil.copyfile(signature, results / signature.name)
        save()
        if args.preflight_only:
            receipt["status"] = "source_preflight_passed_only"
            receipt["finished_utc"] = utc()
            save()
            return 0

        version = run("lean-version", ["lean", "--version"], formal, timeout=60)
        if manifest["lean_commit"] not in version or "4.33.1" not in version:
            raise ValueError(f"Wrong Lean release: {version}")
        receipt["lean_version"] = version
        receipt["mathlib_commit"] = run("git-mathlib", ["git", "rev-parse", "HEAD"],
                                           formal / ".lake/packages/mathlib", timeout=60)
        if receipt["mathlib_commit"] != manifest["mathlib_commit"]:
            raise ValueError("Wrong Mathlib commit")

        # These are the existing canonical library options, applied to the genuine
        # FormalConjectures checkout. No source theorem or proof body is rewritten.
        lakefile = formal / "lakefile.toml"
        initial_lakefile = lakefile.read_text()
        if 'name = "OMAStatements"' in initial_lakefile or 'name = "OMAReductions"' in initial_lakefile:
            raise ValueError("Use a fresh FormalConjectures checkout without pre-existing OMA staging")
        shutil.copyfile(lakefile, results / "lakefile.original.toml")
        with lakefile.open("a") as output:
            for library in ("OMAStatements", "OMAReductions"):
                (formal / library).mkdir(exist_ok=True)
                output.write(f'\n[[lean_lib]]\nname = "{library}"\nglobs = ["{library}.+"]\n'
                             'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
        shutil.copyfile(lakefile, results / "lakefile.staged.toml")
        build_env = dict(os.environ, LEAN_NUM_THREADS="1")
        for index, module in enumerate(manifest["canonical_modules"]):
            run("stage-canonical-" + str(index + 1),
                ["lean", "--run", str(checker / "tools/oma_stage.lean"),
                 str(checker), module, "--git"], formal, build_env)
        run("build-canonical", ["lake", "build", *manifest["canonical_modules"]], formal, build_env)
        raw_path = run("lean-path", ["lake", "env", "printenv", "LEAN_PATH"], formal, build_env, timeout=60)
        paths = [str((formal / p).resolve()) for p in raw_path.split(os.pathsep) if p]
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([str(stage), *paths]))
        receipt["LEAN_PATH"] = env["LEAN_PATH"]
        receipt["canonical_sources"] = {}
        for library in ("OMAStatements", "OMAReductions"):
            for path in sorted((formal / library).rglob("*.lean")):
                relative = path.relative_to(formal)
                receipt["canonical_sources"][str(relative)] = digest(path)
                dest = results / "canonical-source" / relative
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, dest)
        save()

        lean = ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true"]
        for module in manifest["modules"]:
            name = module["name"]
            run("compile-" + name, [*lean, "-o", name + ".olean", name + ".lean"], stage, env)
            receipt["objects"][name] = digest(stage / (name + ".olean"))
            archive_objects(name)
        # Independent kernel replay includes the exact arithmetic and registered
        # donor-slice application. An old object's receipt is
        # never used as evidence for a newly produced object.
        checker_flags = ["--fresh"] if args.fresh_imports else []
        for name in manifest["kernel_modules"]:
            run("kernel-" + name, ["leanchecker", *checker_flags, "-v", name], stage, env)

        run("compile-signatures", [*lean, "-o", "Signatures7759.olean", "Signatures7759.lean"], stage, env)
        receipt["objects"]["Signatures7759"] = digest(stage / "Signatures7759.olean")
        archive_objects("Signatures7759")
        run("kernel-signatures", ["leanchecker", *checker_flags, "-v", "Signatures7759"], stage, env)
        expected_names = [name for module in manifest["modules"] for name in module.get("theorems", [])]
        if len(expected_names) != len(set(expected_names)):
            raise ValueError("Duplicate requested axiom audit name")
        audit = ('import DonorThreeFirst7759\n\n'
                 '/-! Exact named axiom audit for the donor first-slice exclusion. -/\n\n'
                 + ''.join(f'#print axioms {name}\n' for name in expected_names))
        (stage / "Audit7759.lean").write_text(audit)
        (results / "Audit7759.lean").write_text(audit)
        log = run("axioms", [*lean, "Audit7759.lean"], stage, env)
        audited = parse_axioms(log, expected_names)
        receipt["axioms"] = audited
        # Preserve the actual fresh objects whose hashes and kernel exits are
        # recorded above, rather than retaining only reported object hashes.
        for name in receipt["objects"]:
            shutil.copyfile(stage / (name + ".olean"), results / (name + ".olean"))
        receipt["status"] = "passed"
        receipt["finished_utc"] = utc()
        save()
        print(json.dumps({"status": "passed", "stock_verdict": None,
                          "source": receipt["sources"]["lemmas/DonorThreeFirst7759.lean"],
                          "theorems": expected_names}, sort_keys=True), flush=True)
        return 0
    except Exception as error:
        receipt["status"] = "failed"
        receipt["finished_utc"] = utc()
        receipt["error"] = f"{type(error).__name__}: {error}"
        save()
        raise


if __name__ == "__main__":
    sys.exit(main())
