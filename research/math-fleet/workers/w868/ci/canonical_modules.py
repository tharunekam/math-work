#!/usr/bin/env python3
"""Check research modules inside the exact upstream Formal Conjectures project."""
import json
import os
from pathlib import Path
import re

import hosted_modules as core


PROBLEM_MODULE = "FormalConjectures.ErdosProblems.«595»"
PROBLEM_IMPORT = ("import " + PROBLEM_MODULE + "\n").encode()
FORMAL_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def metadata(data):
    # The shared parser handles unquoted Lean module components. Validate the
    # single quoted problem import explicitly. Stage and compile the original bytes.
    if not data.startswith(PROBLEM_IMPORT):
        return core.source_metadata(data)
    result = core.source_metadata(data[len(PROBLEM_IMPORT):])
    result["imports"].insert(0, PROBLEM_MODULE)
    return result


def main():
    root = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
    evidence, formal, receipts = (root / name for name in ("evidence", "formal", "receipts"))
    receipts.mkdir(exist_ok=False)
    manifest_file = Path(__file__).with_name("canonical-modules-manifest.json")
    manifest_bytes = manifest_file.read_bytes()
    manifest = json.loads(manifest_bytes)
    (receipts / "input-manifest.json").write_bytes(manifest_bytes)
    require(manifest["toolchain"] == core.TOOLCHAIN and
            manifest["compiler_commit"] == core.COMPILER_COMMIT and
            manifest["mathlib_revision"] == core.MATHLIB_COMMIT and
            manifest["formal_conjectures"] == FORMAL_COMMIT and
            manifest["mathlib_lock_sha256"] == core.MATHLIB_LOCK_SHA256 and
            set(manifest["allowed_axioms"]) == core.ALLOWED_AXIOMS, "Pin or axiom mismatch")
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = core.TOOLCHAIN
    env.pop("LEAN_SRC_PATH", None)
    object_root = formal / ".lake/build/lib/lean"
    env["LEAN_PATH"] = str(object_root)
    preflight = {"commands": [], "official_sources": manifest["formal_files"], "packages": {}}

    def run(label, command, cwd=formal):
        log = receipts / (label + ".stdout")
        record = core.run_command(command, cwd, env, log)
        preflight["commands"].append(record)
        core.write_json(receipts / "preflight.json", preflight)
        require(record["exit_code"] == 0, f"Preflight failed at {label}; see {log}")
        return log.read_text().strip()

    def validate_project_files():
        for path, digest in manifest["formal_files"].items():
            require(core.sha256(core.within(formal, path).read_bytes()) == digest,
                    f"Upstream source or configuration mismatch: {path}")
        require((formal / "lean-toolchain").read_text().strip() == core.TOOLCHAIN,
                "Upstream Lean toolchain differs")
        require(core.sha256((formal / ".lake/packages/mathlib/lake-manifest.json").read_bytes())
                == core.MATHLIB_LOCK_SHA256, "Mathlib lock differs")

    head = run("evidence-head", ["git", "rev-parse", "HEAD"], evidence)
    require(head == os.environ["GITHUB_SHA"], "Evidence checkout does not match this run")
    require(run("formal-head", ["git", "rev-parse", "HEAD"]) == FORMAL_COMMIT, "Formal project pin differs")
    require(run("canonical-head", ["git", "rev-parse", "HEAD"], root / "canonical")
            == manifest["canonical_base"], "Catalog checkout differs")
    catalog = json.loads((root / "canonical/data/catalog.json").read_bytes())
    require(catalog["meta"]["upstreamCommit"] == FORMAL_COMMIT, "Catalog pins another statement snapshot")
    version = run("version", ["lean", "--version"])
    compiler = run("compiler-commit", ["lean", "--githash"])
    require(re.search(r"\bversion 4\.33\.1(?:,|\s|\))", version) and compiler == core.COMPILER_COMMIT,
            "Compiler identity differs")
    run("mathlib-cache", ["lake", "exe", "cache", "get"])
    validate_project_files()
    lock = json.loads((formal / "lake-manifest.json").read_bytes())
    for pkg in lock["packages"]:
        name = pkg["name"]
        actual = run("package-" + name, ["git", "rev-parse", "HEAD"], formal / lock["packagesDir"] / name)
        require(actual == pkg["rev"], f"Upstream dependency revision differs: {name}")
        preflight["packages"][name] = actual
    require(preflight["packages"]["mathlib"] == core.MATHLIB_COMMIT, "Upstream Mathlib differs")
    run("upstream-problem-build", ["lake", "build", "FormalConjectures/ErdosProblems/595.lean"])
    original_object = object_root / "FormalConjectures/ErdosProblems/595.olean"
    preflight["upstream_problem_object_sha256"] = core.sha256(original_object.read_bytes())
    validate_project_files()
    core.write_json(receipts / "preflight.json", preflight)
    info = {"git_head": head, "compiler": {"version": version, "commit": compiler, "toolchain": core.TOOLCHAIN},
            "platform": {"machine": core.platform.machine(), "system": core.platform.system()},
            "formal_conjectures": FORMAL_COMMIT, "canonical_base": manifest["canonical_base"],
            "mathlib_used": True, "mathlib_preflight_sha256": core.sha256((receipts / "preflight.json").read_bytes()),
            "manifest_sha256": core.sha256(manifest_bytes), "driver_sha256": core.sha256(Path(__file__).read_bytes())}
    core.write_json(receipts / "run.json", info)
    require(not (object_root / "W868Draft").exists(), "Fresh project contains unexpected research objects")
    results = {}
    for row in manifest["modules"]:
        name = row["module"]
        require(re.fullmatch(r"W868Draft\.[A-Za-z][A-Za-z0-9_]*", name) and name not in results,
                f"Duplicate or invalid module: {name}")
        source = core.within(evidence, row["repository_path"])
        data = source.read_bytes()
        parsed = metadata(data)
        require(core.sha256(data) == row["sha256"], f"Source hash differs: {name}")
        require(parsed["expected_declarations"] == row["expected_declarations"],
                f"Source axiom audit list differs: {name}")
        deps = []
        for imported in parsed["imports"]:
            if imported.startswith("W868Draft."):
                require(imported in results, f"Missing dependency for {name}: {imported}")
                deps.append(imported)
            else:
                require(imported == PROBLEM_MODULE or imported.split(".")[0] in {"Mathlib", "Std", "Lean", "Init"},
                        f"Unexpected external import of {name}: {imported}")
        relative = Path(*name.split(".")).with_suffix(".lean")
        staged = formal / relative
        staged.parent.mkdir(parents=True, exist_ok=True)
        staged.write_bytes(data)
        record = {**row, **parsed, "dependencies": deps, "resolved_source_path": source,
                  "staged_path": staged, "staged_relative_path": str(relative)}
        failed_deps = [dep for dep in deps if not results[dep]["passed"]]
        results[name] = core.check_module(record, formal, receipts, env, info, failed_deps)
        receipt = receipts / (name.replace(".", "-") + ".json")
        core.emit_record("W868_MODULE_RECEIPT", {"module": name, "receipt_sha256": core.sha256(receipt.read_bytes()),
                                                "receipt_json": receipt.read_text()})
    passed = all(out["passed"] for out in results.values()) and all(t in results for t in manifest["target_modules"])
    summary = {**info, "passed": passed, "expected_modules": len(manifest["modules"]),
               "passed_modules": sum(item["passed"] for item in results.values()),
               "expected_axiom_reports": sum(len(row["expected_declarations"]) for row in manifest["modules"]),
               "modules": {name: result["status"] for name, result in results.items()}}
    core.write_json(receipts / "summary.json", summary)
    core.emit_record("W868_SUMMARY", summary)
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
