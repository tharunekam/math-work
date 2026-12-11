"""Verify exact actual-code sources over genuine pinned Lean/Mathlib imports.

This driver produces research-support receipts, not official registered-target
acceptance. Existing mathematical sources are copied without modification.
"""
from __future__ import annotations

from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def identity(path: Path) -> dict:
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def now() -> str:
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
        if set(axioms) - ALLOWED or len(axioms) != len(set(axioms)):
            raise ValueError("Unapproved or duplicate axiom: " + match[0])
        found[match[1]] = axioms
        cursor = match.end()
    if output[cursor:].strip():
        raise ValueError("Unparsed trailing axiom audit text")
    if set(found) != set(names) or list(found) != names:
        raise ValueError("Missing, unexpected, or reordered named theorem report")
    return found


def main() -> None:
    root = Path.cwd()
    evidence, formal, canonical = (root / name for name in ("evidence", "formal", "canonical"))
    here = Path(__file__).resolve().parent
    manifest = json.loads((here / "inputs.json").read_text())
    stage = root / "stage-actual-code-7759"
    results = root / "results" / "actual-code-7759"
    results.mkdir(parents=True, exist_ok=True)
    stage.mkdir(exist_ok=True)
    if any(stage.iterdir()):
        raise RuntimeError("A fresh empty stage is required")
    receipt = {"session": manifest["session"], "status": "running", "stock_verdict": None,
               "scope": "Finite actual-code support certificate; registered H2 remains open",
               "kernel_mode": "each_target_module_over_genuine_imports",
               "started_utc": now(), "manifest": identity(here / "inputs.json"),
               "driver": identity(Path(__file__)), "sources": {}, "objects": {}, "commands": []}
    for name in ("verify.py", "inputs.json", "Signatures7759.lean"):
        shutil.copyfile(here / name, results / name)

    def save() -> None:
        tmp = results / "receipt.json.tmp"
        tmp.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        tmp.replace(results / "receipt.json")

    def run(label: str, argv: list[str], cwd: Path, env: dict | None = None,
            timeout: int = 1800) -> str:
        print(f"[{label}] {argv}", flush=True)
        out, err = results / (label + ".stdout"), results / (label + ".stderr")
        row = {"label": label, "argv": argv, "cwd": str(cwd), "started_utc": now(),
               "stdout": out.name, "stderr": err.name, "exit_code": None}
        if env is not None:
            row["LEAN_PATH"] = env.get("LEAN_PATH")
        receipt["commands"].append(row)
        save()
        start = time.monotonic()
        try:
            with out.open("wb") as o, err.open("wb") as e:
                process = subprocess.run(argv, cwd=cwd, env=env, stdout=o, stderr=e,
                                         timeout=timeout, check=False)
            row["exit_code"] = process.returncode
        finally:
            row["elapsed_seconds"] = round(time.monotonic() - start, 6)
            row["finished_utc"] = now()
            for key, path in (("stdout", out), ("stderr", err)):
                if path.exists():
                    row[key + "_identity"] = identity(path)
            save()
        if process.returncode:
            print(out.read_text(errors="replace")[-14000:], flush=True)
            print(err.read_text(errors="replace")[-14000:], flush=True)
            raise RuntimeError(f"{label}: exit {process.returncode}")
        return out.read_text().strip()

    try:
        for label, directory, expected in (
            ("formal", formal, manifest["formal_commit"]),
            ("canonical", canonical, manifest["canonical_commit"]),
            ("mathlib", formal / ".lake/packages/mathlib", manifest["mathlib_commit"]),
        ):
            actual = run("git-" + label, ["git", "rev-parse", "HEAD"], directory, timeout=60)
            if actual != expected:
                raise ValueError(f"Wrong {label} commit: {actual}")
            receipt[label + "_commit"] = actual
        receipt["evidence_commit"] = run("git-evidence", ["git", "rev-parse", "HEAD"], evidence, timeout=60)
        if receipt["evidence_commit"] != os.environ["GITHUB_SHA"]:
            raise ValueError("Evidence is not the exact workflow commit")
        catalog = json.loads((canonical / "data/catalog.json").read_text())
        if catalog["meta"]["upstreamCommit"] != manifest["formal_commit"]:
            raise ValueError("The canonical upstream toolchain pin changed")
        if (formal / "lean-toolchain").read_text().strip() != manifest["lean_toolchain"]:
            raise ValueError("Wrong requested Lean release")
        version = run("lean-version", ["lean", "--version"], formal, timeout=60)
        if manifest["lean_commit"] not in version or "4.33.1" not in version:
            raise ValueError("Wrong compiler bytes/version")
        receipt["lean_version"] = version
        receipt["canonical_catalog"] = identity(canonical / "data/catalog.json")
        for module in manifest["modules"]:
            src = evidence / module["source"]
            actual = identity(src)
            if actual["sha256"] != module["sha256"]:
                raise ValueError("Source changed: " + module["source"])
            receipt["sources"][module["source"]] = actual
            dest = stage / (module["name"].replace(".", "/") + ".lean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, dest)
            copy = results / "sources" / module["source"]
            copy.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, copy)
        sig = here / "Signatures7759.lean"
        if identity(sig)["sha256"] != manifest["signature_sha256"]:
            raise ValueError("Expected signature source changed")
        shutil.copyfile(sig, stage / sig.name)
        paths = run("lean-path", ["lake", "env", "printenv", "LEAN_PATH"], formal, timeout=120)
        search = [str((formal / x).resolve()) for x in paths.split(os.pathsep) if x]
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([str(stage), *search]))
        receipt["LEAN_PATH"] = env["LEAN_PATH"]
        lean = ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true"]
        for module in [*manifest["modules"], {"name": "Signatures7759"}]:
            name = module["name"]
            file = name.replace(".", "/")
            run("compile-" + name, [*lean, "-o", file + ".olean", file + ".lean"], stage, env)
            for path in sorted((stage / file).parent.glob(Path(file).name + ".*")):
                if path.suffix == ".lean":
                    continue
                rel = path.relative_to(stage)
                receipt["objects"][str(rel)] = identity(path)
                dest = results / "objects" / rel
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, dest)
            save()
            run("kernel-" + name, ["leanchecker", "-v", name], stage, env)
        names = manifest["owned_theorems"] + manifest["signature_theorems"]
        if len(set(names)) != len(names):
            raise ValueError("Duplicate expected theorem name")
        audit = "import Signatures7759\n" + "".join(
            "#print axioms " + name + "\n" for name in names)
        (stage / "Audit7759.lean").write_text(audit)
        (results / "Audit7759.lean").write_text(audit)
        output = run("named-axioms", [*lean, "Audit7759.lean"], stage, env)
        found = parse_axioms(output, names)
        receipt["axioms"] = found
        receipt["status"] = "passed"
        receipt["finished_utc"] = now()
        save()
        print(json.dumps({"status": "passed", "stock_verdict": None,
                          "owned_theorems": len(manifest["owned_theorems"]), "signature_contracts": len(manifest["signature_theorems"]), "objects": len(receipt["objects"])}), flush=True)
    except Exception as error:
        receipt["status"] = "failed"
        receipt["error"] = f"{type(error).__name__}: {error}"
        receipt["finished_utc"] = now()
        save()
        raise


if __name__ == "__main__":
    main()
