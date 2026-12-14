#!/usr/bin/env python3
"""Pinned conditional H3 glue check. This never emits a stock solution verdict."""

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import time
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path.cwd().resolve()
PACKAGE = Path(__file__).resolve().parent
MANIFEST = json.loads((PACKAGE / "manifest.json").read_text())
HARNESS = ROOT / "harness"
ORIGINAL = ROOT / "original"
UPSTREAM = ROOT / "upstream"
FORMAL = ROOT / "formal"
RESULT = ROOT / "result"
MODULES = RESULT / "modules"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SEAM = b"section\nnamespace WitegRejectedCover\nopen WitegForest\ntheorem registered_premise_of_rows"


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def git_blob(path):
    data = Path(path).read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def record(path):
    path = Path(path)
    return {"path": str(path), "bytes": path.stat().st_size, "sha256": sha(path)}


def write_json(name, data):
    RESULT.mkdir(exist_ok=True)
    (RESULT / name).write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def command(name, argv, seconds, cwd=FORMAL, env=None):
    """Every invoked checker/build command retains raw streams and its real exit."""
    RESULT.mkdir(exist_ok=True)
    receipts = RESULT / "commands.json"
    rows = json.loads(receipts.read_text()) if receipts.exists() else []
    need(not any(row["name"] == name for row in rows), "duplicate command stage: " + name)
    out, err, stats = [RESULT / (name + "." + suffix) for suffix in ["stdout", "stderr", "resources"]]
    actual = ["/usr/bin/time", "-v", "-o", str(stats), "timeout", "--kill-after=30s",
              str(seconds) + "s", *map(str, argv)]
    started = datetime.now(timezone.utc).isoformat()
    begin = time.monotonic()
    with out.open("wb") as stdout, err.open("wb") as stderr:
        process = subprocess.run(actual, cwd=cwd, env=env, stdout=stdout, stderr=stderr)
    row = {"name": name, "argv": list(map(str, argv)), "executed_argv": actual,
           "cwd": str(cwd), "started_utc": started, "elapsed_seconds": time.monotonic() - begin,
           "exit_code": process.returncode, "stdout": record(out), "stderr": record(err),
           "resources": record(stats), "LEAN_PATH": (env or os.environ).get("LEAN_PATH")}
    rows.append(row)
    write_json("commands.json", rows)
    print(json.dumps(row), flush=True)
    if process.returncode:
        print(out.read_text(errors="replace")[-12000:], err.read_text(errors="replace")[-4000:], flush=True)
    need(process.returncode == 0, name + " exited " + str(process.returncode))
    return row


def inspect_sources(prefix):
    need(sha(prefix) == MANIFEST["prefix_sha256"], "original prefix SHA256")
    need(git_blob(prefix) == MANIFEST["prefix_git_blob"], "original prefix git blob")
    expected = set(MANIFEST["sources"])
    actual = {p.name for p in (PACKAGE / "sources").iterdir()}
    need(actual == expected, "unlisted or missing source file")
    files = []
    for name, binding in MANIFEST["sources"].items():
        path = PACKAGE / "sources" / name
        need(path.is_file() and not path.is_symlink(), "source must be a regular file: " + name)
        need(path.stat().st_size == binding["bytes"] and sha(path) == binding["sha256"], "source binding: " + name)
        text = path.read_text()
        need(not re.search(r"(?m)^\s*(?:theorem|def)\s+(?:_root_\.)?OMA\.solution\b", text), "unexpected solution declaration")
        need(not re.search(r"(?m)^\s*(?:axiom|opaque)\s+", text), "unreviewed axiom/opaque declaration")
        need(not re.search(r"\b(?:sorry|admit|sorryAx|native_decide)\b", text), "forbidden proof escape")
        files.append(record(path))
    original = Path(prefix).read_bytes()
    tail = (PACKAGE / "sources/H3SemanticTailB3e8.lean").read_bytes()
    need(original.count(SEAM) == 1 and tail.count(SEAM) == 1, "semantic split seam")
    need(original[original.index(SEAM):] == tail[tail.index(SEAM):], "semantic tail changed")
    numeric = (PACKAGE / "sources/PureNumericDefault.lean").read_text()
    original_text = original.decode()
    table_rows = {}
    for name, size in [("ordinaryRows", 849), ("sixHoleRows", 73)]:
        pattern = r"(?m)^def " + name + r"\s*:\s*List Nat\s*:=\s*\[([^\]]*)\]"
        inherited = re.findall(pattern, original_text)
        current = re.findall(pattern, numeric)
        need(len(inherited) == len(current) == 1 and inherited == current, "original table source: " + name)
        values = [int(x.strip()) for x in current[0].split(",") if x.strip()]
        need(len(values) == len(set(values)) == size, "original table coverage: " + name)
        table_rows[name] = {"length": len(values), "literal_sha256": hashlib.sha256(current[0].encode()).hexdigest()}
    return {"sources": files, "semantic_tail_byte_identical": True, "tables": table_rows,
            "original_mode_row_obligations": 922, "concrete_row_closures_supplied": 0}


def source():
    RESULT.mkdir(exist_ok=True)
    need(os.environ.get("GITHUB_REPOSITORY") == MANIFEST["repository"], "repository binding")
    need(os.environ.get("GITHUB_REF") == "refs/heads/" + MANIFEST["branch"], "branch binding")
    head = git(HARNESS, "rev-parse", "HEAD")
    need(head == os.environ.get("GITHUB_SHA"), "event commit binding")
    need(git(ORIGINAL, "rev-parse", "HEAD") == MANIFEST["prefix_commit"], "prefix commit")
    need(git(UPSTREAM, "rev-parse", "HEAD") == MANIFEST["upstream_commit"], "upstream commit")
    need(git(FORMAL, "rev-parse", "HEAD") == MANIFEST["formal_commit"], "formal-conjectures commit")
    owned = [PACKAGE / "check.py", PACKAGE / "manifest.json", HARNESS / MANIFEST["workflow_path"]]
    owned += sorted((PACKAGE / "sources").iterdir())
    optional = PACKAGE / "DependencyAuditB3e8.lean"
    if optional.exists():
        owned.append(optional)
    for path in owned:
        rel = str(path.relative_to(HARNESS))
        need(git_blob(path) == git(HARNESS, "rev-parse", "HEAD:" + rel), "checked-out harness file differs: " + rel)
    checked = inspect_sources(ORIGINAL / MANIFEST["prefix_path"])
    canonical = []
    for binding in MANIFEST["upstream_inputs"]:
        path = UPSTREAM / binding["path"]
        need(path.is_file() and not path.is_symlink(), "canonical source missing")
        need(git_blob(path) == binding["git_blob"], "canonical source blob: " + binding["path"])
        canonical.append({"repository_path": binding["path"], "git_blob": binding["git_blob"], **record(path)})
    catalog = json.loads((UPSTREAM / "data/catalog.json").read_text())
    need(catalog["meta"]["upstreamCommit"] == MANIFEST["formal_commit"], "catalog toolchain pin")
    need(not MODULES.exists(), "fresh result module directory required")
    MODULES.mkdir()
    for name in MANIFEST["sources"]:
        shutil.copyfile(PACKAGE / "sources" / name, MODULES / name)
    shutil.copyfile(PACKAGE / "check.py", RESULT / "check.py")
    shutil.copyfile(PACKAGE / "manifest.json", RESULT / "manifest.json")
    shutil.copyfile(HARNESS / MANIFEST["workflow_path"], RESULT / "workflow.yml")
    if optional.exists():
        shutil.copyfile(optional, RESULT / optional.name)
    shutil.copyfile(ORIGINAL / MANIFEST["prefix_path"], RESULT / "inherited-H3Prefix0366.lean")
    write_json("source-binding.json", {
        "session_id": MANIFEST["session_id"], "harness_commit": head,
        "github_run_id": os.environ.get("GITHUB_RUN_ID"), "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "github_workflow_ref": os.environ.get("GITHUB_WORKFLOW_REF"),
        "manifest_sha256": sha(PACKAGE / "manifest.json"), "driver_sha256": sha(PACKAGE / "check.py"),
        "workflow_sha256": sha(HARNESS / MANIFEST["workflow_path"]),
        "prefix_commit": MANIFEST["prefix_commit"], "upstream_commit": MANIFEST["upstream_commit"],
        "formal_commit": MANIFEST["formal_commit"], "canonical_inputs": canonical,
        "catalog_meta": catalog["meta"], "source_audit": checked,
        "claim": MANIFEST["claim"], "stock_verdict": None})


def install():
    directory = Path(os.environ["RUNNER_TEMP"])
    archive = directory / "lean-h3-b3e8.tar.zst"
    command("download-compiler", ["curl", "--fail", "--location", "--retry", "3",
            "--output", archive, MANIFEST["lean_url"]], 1200, cwd=ROOT)
    need(sha(archive) == MANIFEST["lean_archive_sha256"], "compiler archive SHA256")
    write_json("compiler-archive.json", {"url": MANIFEST["lean_url"], **record(archive)})
    command("extract-compiler", ["tar", "--zstd", "-xf", archive, "-C", directory], 300, cwd=ROOT)
    bin_dir = directory / ("lean-" + MANIFEST["lean_version"] + "-linux") / "bin"
    need((bin_dir / "lean").is_file() and (bin_dir / "leanchecker").is_file(), "compiler/checker installation")
    with Path(os.environ["GITHUB_PATH"]).open("a") as stream:
        stream.write(str(bin_dir) + "\n")
    archive.unlink()


def cache():
    need(git(FORMAL, "rev-parse", "HEAD") == MANIFEST["formal_commit"], "formal-conjectures commit changed")
    command("lean-version", ["lean", "--version"], 30)
    version = (RESULT / "lean-version.stdout").read_text()
    need(MANIFEST["lean_version"] in version and MANIFEST["lean_commit"] in version, "compiler identity")
    write_json("executables.json", {name: record(Path(shutil.which(name)).resolve()) for name in ["lean", "leanchecker", "lake"]})
    command("mathlib-cache", ["lake", "exe", "cache", "get"], 1800)
    need(git(FORMAL / ".lake/packages/mathlib", "rev-parse", "HEAD") == MANIFEST["mathlib_commit"], "Mathlib pin")
    lock = json.loads((FORMAL / "lake-manifest.json").read_text())
    packages = []
    for package in lock["packages"]:
        need(package["type"] == "git", "unhandled package source type")
        repo = FORMAL / ".lake/packages" / package["name"]
        need(git(repo, "rev-parse", "HEAD") == package["rev"], "package revision: " + package["name"])
        need(git(repo, "diff", "HEAD", "--", "*.lean") == "", "modified package source: " + package["name"])
        packages.append({"name": package["name"], "commit": package["rev"]})
    need(git(FORMAL, "diff", "HEAD", "--", "*.lean", "lake-manifest.json") == "", "formal tracked source/manifest changed")
    write_json("dependency-pins.json", {"formal_commit": MANIFEST["formal_commit"],
               "mathlib_commit": MANIFEST["mathlib_commit"], "packages": packages,
               "lake_manifest": record(FORMAL / "lake-manifest.json")})


def prepare():
    dest = FORMAL / "OMAReductions"
    need(not dest.exists(), "unexpected preexisting OMAReductions sources")
    dest.mkdir()
    reductions = [row for row in MANIFEST["upstream_inputs"] if row["path"].startswith("reductions/")]
    need(len(reductions) == 9, "canonical reduction count")
    staged = []
    for row in reductions:
        source_path = UPSTREAM / row["path"]
        need(git_blob(source_path) == row["git_blob"], "canonical source changed")
        name = "R_" + re.sub(r"[^A-Za-z0-9]", "_", source_path.stem)
        output = dest / (name + ".lean")
        shutil.copyfile(source_path, output)
        staged.append({"module": "OMAReductions." + name, **record(output)})
    lakefile = FORMAL / "lakefile.toml"
    before = lakefile.read_text()
    need('name = "OMAReductions"' not in before, "unexpected library already configured")
    library = '\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n'
    lakefile.write_text(before + library)
    (RESULT / "lakefile.original.toml").write_text(before)
    shutil.copyfile(lakefile, RESULT / "lakefile.prepared.toml")
    write_json("staged-canonical-sources.json", staged)
    canonical_dir = RESULT / "canonical-sources"
    canonical_dir.mkdir()
    for path in dest.iterdir():
        shutil.copyfile(path, canonical_dir / path.name)
    for row in MANIFEST["upstream_inputs"]:
        if row["path"].startswith("tools/"):
            shutil.copyfile(UPSTREAM / row["path"], canonical_dir / Path(row["path"]).name)


def build():
    command("canonical-build", ["lake", "build", MANIFEST["required_module"]], 2400)
    command("canonical-no-build", ["lake", "--no-build", "--no-cache", "build", MANIFEST["required_module"]], 300)
    built = FORMAL / ".lake/build/lib/lean"
    problem = built / "FormalConjectures/ErdosProblems/1052.olean"
    need(problem.is_file() and problem.stat().st_size > 0, "actual FC1052 object missing")
    objects = sorted((built / "OMAReductions").glob("*.olean"))
    need(len(objects) == 9, "canonical native object count")
    all_objects = sorted((built / "OMAReductions").glob("*.olean*"))
    all_objects += sorted(problem.parent.glob("1052.olean*"))
    write_json("native-imports.json", [record(p) for p in all_objects])
    with tarfile.open(RESULT / "native-imports.tar.gz", "w:gz") as archive:
        for path in all_objects:
            archive.add(path, arcname=str(path.relative_to(FORMAL)), recursive=False)


def lean_environment():
    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=FORMAL, text=True).strip()
    env = dict(os.environ)
    entries = [str((FORMAL / item).resolve()) for item in path.split(os.pathsep) if item]
    env["LEAN_PATH"] = os.pathsep.join([str(MODULES), *entries])
    return env


def check_messages(module):
    out = RESULT / ("compile-" + module + ".stdout")
    messages = [json.loads(line) for line in out.read_text().splitlines() if line.strip()]
    need(all(m.get("severity") == "information" for m in messages), "noninformational compiler diagnostic: " + module)
    need((RESULT / ("compile-" + module + ".stderr")).read_bytes() == b"", "compiler standard error: " + module)
    audits = []
    for i, line in enumerate((MODULES / (module + ".lean")).read_text().splitlines(), 1):
        if not line.startswith("#print axioms "):
            continue
        name = line.removeprefix("#print axioms ")
        matches = [m for m in messages if m.get("data", "").startswith("'" + name + "' ")
                   and Path(m.get("fileName", "")).name == module + ".lean"
                   and m.get("pos", {}).get("line") == i and m.get("pos", {}).get("column") == 0]
        need(len(matches) == 1, "exact-position axiom report: " + name)
        report = " ".join(matches[0]["data"].split())
        axioms = set()
        if report != "'" + name + "' does not depend on any axioms":
            match = re.fullmatch("'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", report)
            need(match, "malformed axiom report: " + name)
            axioms = {x.strip() for x in match[1].split(",") if x.strip()}
        need(axioms <= ALLOWED_AXIOMS, "forbidden axiom: " + report)
        audits.append({"name": name, "source_line": i, "axioms": sorted(axioms), "report": report})
    need(len(messages) == len(audits), "unexpected informational message: " + module)
    return audits


def check():
    env = lean_environment()
    audits = []
    for module in MANIFEST["compile_order"]:
        source_path = MODULES / (module + ".lean")
        need(sha(source_path) == MANIFEST["sources"][source_path.name]["sha256"], "module input changed")
        object_path = MODULES / (module + ".olean")
        need(not object_path.exists(), "preexisting module object: " + module)
        command("compile-" + module, ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true",
                "-M3500", "--json", "-o", object_path, source_path], 1200, cwd=MODULES, env=env)
        audits.extend(check_messages(module))
        need(object_path.is_file() and object_path.stat().st_size > 0, "missing module object")
        command("kernel-" + module, ["leanchecker", "-v", module], 1200, cwd=MODULES, env=env)
        need((RESULT / ("kernel-" + module + ".stderr")).read_bytes() == b"", "kernel standard error")
        need("replaying " + module in (RESULT / ("kernel-" + module + ".stdout")).read_text().splitlines(), "kernel replay marker")
    need(len(audits) == 14, "named axiom report count")
    write_json("conditional-glue.json", {
        "status": "CONDITIONAL_GLUE_VERIFIED", "session_id": MANIFEST["session_id"],
        "claim": MANIFEST["claim"], "source_binding_sha256": sha(RESULT / "source-binding.json"),
        "dependency_pins_sha256": sha(RESULT / "dependency-pins.json"),
        "native_imports_sha256": sha(RESULT / "native-imports.json"),
        "commands_sha256_at_acceptance": sha(RESULT / "commands.json"),
        "canonical_H3_type": MANIFEST["required_type"], "original_mode_row_obligations": 922,
        "concrete_row_closures_supplied": 0, "all_row_premises_remain_explicit": True,
        "strict_warning_check": True, "synchronous_elaboration": True, "axiom_audits": audits,
        "objects": [record(p) for p in sorted(MODULES.glob("*.olean*"))],
        "full_H3_proof": False, "stock_verdict": None})
    print((RESULT / "conditional-glue.json").read_text(), flush=True)


def dependencies():
    need((RESULT / "conditional-glue.json").is_file(), "conditional glue must pass before optional dependency tooling")
    source_path = PACKAGE / "DependencyAuditB3e8.lean"
    need(source_path.is_file(), "dependency tooling source missing")
    shutil.copyfile(source_path, MODULES / source_path.name)
    env = lean_environment()
    env["H3_DEPENDENCY_OUTPUT"] = str(RESULT / "constant-dependencies.json")
    command("constant-dependencies", ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true",
            "-M3500", MODULES / source_path.name], 600, cwd=MODULES, env=env)
    output = json.loads((RESULT / "constant-dependencies.json").read_text())
    need(output["missing_constants"] == [], "incomplete dependency closure")
    write_json("dependency-tooling-receipt.json", {"tooling_only": True, "source": record(source_path),
               "output": record(RESULT / "constant-dependencies.json"), "source_pruning_performed": False})


if __name__ == "__main__":
    need(__debug__, "do not run optimized Python")
    if len(sys.argv) == 3 and sys.argv[1] == "draft":
        print(json.dumps({"status": "DRAFT_SOURCE_VALIDATED_ONLY", **inspect_sources(Path(sys.argv[2]))}, indent=2))
        raise SystemExit(0)
    modes = {"source": source, "install": install, "cache": cache, "prepare": prepare,
             "build": build, "check": check, "dependencies": dependencies}
    need(len(sys.argv) == 2 and sys.argv[1] in modes, "usage: check.py source|install|cache|prepare|build|check|dependencies")
    try:
        modes[sys.argv[1]]()
    except Exception as error:
        write_json("failure-" + sys.argv[1] + ".json", {"stage": sys.argv[1], "error": repr(error),
                   "full_H3_proof": False, "stock_verdict": None})
        raise
