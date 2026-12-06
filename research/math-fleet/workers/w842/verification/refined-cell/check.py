"""Compile and freshly import the exact reviewed affine-cell arithmetic module."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import subprocess
import sys
import traceback

EVIDENCE = Path(sys.argv[1]).resolve()
FORMAL = Path(sys.argv[2]).resolve()
OUTPUT = Path(sys.argv[3]).resolve()
OUTPUT.mkdir(parents=True, exist_ok=True)
HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "request.json").read_bytes())
COMMANDS = []
RESULT = {"ok": False, "verdict": "pending", "errors": [], "pins": PINS}
BASE_ENV = {**os.environ, "LEAN_NUM_THREADS": "1"}

def save_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()

def command(label, args, cwd, env=None, timeout=1800, echo=True, required=True):
    record = {"label": label, "argv": [str(arg) for arg in args], "cwd": str(cwd),
              "started_at": datetime.now(timezone.utc).isoformat(timespec="seconds")}
    stdout_path = OUTPUT / (label + ".stdout")
    stderr_path = OUTPUT / (label + ".stderr")
    print("BEGIN COMMAND " + json.dumps(record, sort_keys=True), flush=True)
    with stdout_path.open("wb") as stdout, stderr_path.open("wb") as stderr:
        try:
            process = subprocess.run(args, cwd=cwd, env=env or BASE_ENV,
                                     stdout=stdout, stderr=stderr, timeout=timeout)
            status = process.returncode
        except subprocess.TimeoutExpired:
            status = 124
    record.update(exit_code=status, stdout_sha256=digest(stdout_path.read_bytes()),
                  stderr_sha256=digest(stderr_path.read_bytes()),
                  finished_at=datetime.now(timezone.utc).isoformat(timespec="seconds"))
    COMMANDS.append(record)
    (OUTPUT / (label + ".exit")).write_text(str(status) + "\n")
    save_json(OUTPUT / "commands.json", COMMANDS)
    if echo or status:
        for stream in ("stdout", "stderr"):
            print("BEGIN RAW " + label + " " + stream, flush=True)
            print((OUTPUT / (label + "." + stream)).read_text(errors="replace"), end="", flush=True)
            print("\nEND RAW " + label + " " + stream, flush=True)
    print("END COMMAND " + json.dumps(record, sort_keys=True), flush=True)
    if required and status != 0:
        raise RuntimeError(label + " exited " + str(status))
    return status

def perform():
    assert git(EVIDENCE, "rev-parse", "HEAD") == os.environ["GITHUB_SHA"]
    assert git(FORMAL, "rev-parse", "HEAD") == PINS["formal"]
    source = (EVIDENCE / PINS["source_path"]).read_bytes()
    assert len(source) == PINS["source_bytes"]
    assert digest(source) == PINS["source_sha256"]
    assert git_blob(source) == PINS["source_blob"]
    assert git(EVIDENCE, "rev-parse", "HEAD:" + PINS["source_path"]) == PINS["source_blob"]
    review = (EVIDENCE / PINS["review_path"]).read_bytes()
    assert git_blob(review) == PINS["review_blob"]
    assert git(EVIDENCE, "rev-parse", "HEAD:" + PINS["review_path"]) == PINS["review_blob"]
    assert (FORMAL / "lean-toolchain").read_text().strip() == PINS["toolchain"]
    package_manifest = json.loads((FORMAL / "lake-manifest.json").read_bytes())
    packages = {entry["name"]: entry["rev"] for entry in package_manifest["packages"]}
    assert packages["mathlib"] == PINS["mathlib"]
    input_dir = OUTPUT / "sources"
    input_dir.mkdir()
    source_path = input_dir / "RefinedCellBound.lean"
    source_path.write_bytes(source)
    (input_dir / "static-review.json").write_bytes(review)
    shutil.copyfile(FORMAL / "lean-toolchain", OUTPUT / "lean-toolchain")
    shutil.copyfile(FORMAL / "lake-manifest.json", OUTPUT / "lake-manifest.json")
    save_json(OUTPUT / "source-binding.json", {
        "research_run_commit": os.environ["GITHUB_SHA"], "original_reviewed_source_commit": PINS["source_commit"],
        "source": {"path": PINS["source_path"], "blob": git_blob(source), "sha256": digest(source), "bytes": len(source)},
        "formal": PINS["formal"], "mathlib": PINS["mathlib"], "packages": packages,
        "scope": "Generic layer arithmetic and conditional palette consequences. Incidence and palette realization remain hypotheses."
    })
    command("install-toolchain", ["elan", "toolchain", "install", PINS["toolchain"]], FORMAL, timeout=900)
    command("compiler-version", ["lean", "--version"], FORMAL, timeout=60)
    version = (OUTPUT / "compiler-version.stdout").read_text().strip()
    assert "version 4.33.1" in version and PINS["lean_commit"] in version
    status = command("mathlib-cache-1", ["lake", "exe", "cache", "get"], FORMAL,
                     timeout=1800, echo=False, required=False)
    if status != 0:
        command("mathlib-cache-2", ["lake", "exe", "cache", "get"], FORMAL, timeout=1800, echo=False)
    actual_packages = {}
    for name, expected in packages.items():
        actual = git(FORMAL / ".lake/packages" / name, "rev-parse", "HEAD")
        assert actual == expected, name
        actual_packages[name] = actual
    save_json(OUTPUT / "actual-package-revisions.json", actual_packages)

    command("lean-path", ["lake", "env", "printenv", "LEAN_PATH"], FORMAL, timeout=120)
    paths = (OUTPUT / "lean-path.stdout").read_text().strip().split(os.pathsep)
    objects = OUTPUT / "objects"
    objects.mkdir()
    env = {**BASE_ENV, "LEAN_PATH": os.pathsep.join([str(objects), *[str((FORMAL / p).resolve()) for p in paths if p]])}
    save_json(OUTPUT / "lean-import-paths.json", env["LEAN_PATH"].split(os.pathsep))
    lean_options = ["--root=" + str(input_dir), "--json", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
    command("compile", ["lean", *lean_options, "-o", str(objects / "RefinedCellBound.olean"), str(source_path)],
            FORMAL, env, timeout=1800)

    marker = "W842_REFINED_CELL_AUDIT_" + secrets.token_hex(16)
    lines = ["import RefinedCellBound", "", '#print "' + marker + '"']
    positions = []
    for declaration in PINS["declarations"]:
        lines.append("#check _root_." + declaration)
        check_line = len(lines)
        lines.append("#print axioms _root_." + declaration)
        positions.append((declaration, check_line, len(lines)))
    audit_source = input_dir / "FreshImport.lean"
    audit_source.write_text("\n".join(lines) + "\n")
    command("fresh-import", ["lean", *lean_options, str(audit_source)], FORMAL, env, timeout=600)
    messages = [json.loads(line) for line in (OUTPUT / "fresh-import.stdout").read_text().splitlines() if line.strip()]
    assert all(message.get("severity") != "error" for message in messages)
    def at(line):
        return [message for message in messages
                if message.get("fileName") == str(audit_source)
                and message.get("severity") == "information"
                and message.get("pos") == {"line": line, "column": 0}
                and not message.get("caption")]
    markers = at(3)
    assert len(markers) == 1 and markers[0]["data"] == marker
    reports = []
    for declaration, check_line, axiom_line in positions:
        checked = at(check_line)
        assert len(checked) == 1 and checked[0]["data"].startswith(declaration)
        audited = at(axiom_line)
        assert len(audited) == 1
        statement = audited[0]["data"].strip()
        match = re.fullmatch(re.escape("'" + declaration + "'") + r" depends on axioms: \[([^\]]*)\]", statement)
        if match:
            axioms = sorted({item.strip() for item in match[1].replace("\n", " ").split(",") if item.strip()})
        else:
            assert statement == "'" + declaration + "' does not depend on any axioms"
            axioms = []
        assert set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}, declaration
        reports.append({"declaration": declaration, "actual_type": checked[0]["data"],
                        "axioms": axioms, "raw_axiom_report": statement})
    objects_digest = {path.name: digest(path.read_bytes()) for path in objects.iterdir() if path.is_file()}
    RESULT.update(ok=True, verdict="accepted", kind="native research module", compiler=version,
                  declarations=reports, audit_marker=marker, object_sha256=objects_digest,
                  checked_source_sha256=digest(source), checked_source_blob=git_blob(source),
                  run_commit=os.environ["GITHUB_SHA"])
    print("NATIVE REFINED CELL ACCEPTED " + json.dumps(RESULT, sort_keys=True), flush=True)

try:
    perform()
except Exception:
    details = traceback.format_exc()
    RESULT.update(ok=False, verdict="failed")
    RESULT["errors"].append(details)
    (OUTPUT / "failure.txt").write_text(details)
    print(details, flush=True)
finally:
    save_json(OUTPUT / "verdict.json", RESULT)
    save_json(OUTPUT / "commands.json", COMMANDS)
    print("NATIVE REFINED CELL VERDICT " + json.dumps(RESULT, sort_keys=True), flush=True)
raise SystemExit(0 if RESULT["ok"] else 1)
