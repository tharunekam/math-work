#!/usr/bin/env python3
"""Strict check of the warning-repaired conditional prefix; never a stock verdict."""

import difflib
import hashlib
import json
import os
import re
import runpy
import shutil
import subprocess
import sys
import tarfile
import time
import zipfile
from pathlib import Path

ROOT = Path.cwd()
HARNESS = ROOT / "harness"
INPUTS = ROOT / "inputs"
FORMAL = ROOT / "formal"
RESULT = ROOT / "result"
REL = Path("verification/erdos1052/session-0366/prefix")
ARCHIVE = INPUTS / "verification/erdos1052/session-da78/h3-prefix"
ARCHIVE_COMMIT = "72810b73c2152aac1614a7cb6000d8fb03b856b8"
ORIGINAL_SHA = "119cbb488a5b96036990c672f413a67c45573a058fbda9e5c357f11b5f1edd14"
CANDIDATE_SHA = "7a964dc11f6f285a0a4060c638e2a57cf38cb782f1679dd48db62beef9d12613"
MODULE = "OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1"
TARGET = "H3Prefix0366"
NAMES = ["WitegRegisteredStart.initial_state", "WitegRegisteredBalance.from_registered",
         "WitegRegisteredLive.initial", "WitegNumericInstructions.finish",
         "WitegRejectedCover.registered_of_rows"]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write_json(name, value):
    (RESULT / name).write_text(json.dumps(value, indent=2) + "\n")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def source():
    RESULT.mkdir(exist_ok=True)
    need(git(INPUTS, "rev-parse", "HEAD") == ARCHIVE_COMMIT, "archive commit")
    manifest = json.loads((HARNESS / REL / "repair.json").read_text())
    original = ARCHIVE / "raw-result/H3Bridge.lean"
    candidate = HARNESS / "lemmas/H3Prefix0366.lean"
    need(manifest["original_commit"] == ARCHIVE_COMMIT, "manifest input revision")
    need(manifest["original_path"] == str(original.relative_to(INPUTS)), "original path")
    need(manifest["candidate_path"] == "lemmas/H3Prefix0366.lean", "candidate path")
    need(sha(original) == manifest["original_sha256"] == ORIGINAL_SHA, "original bytes")
    need(sha(candidate) == manifest["candidate_sha256"] == CANDIDATE_SHA, "candidate bytes")
    need(candidate.stat().st_size == manifest["candidate_bytes"], "candidate length")
    generated = RESULT / "generated-prefix.lean"
    subprocess.run([sys.executable, "-I", str(HARNESS / REL / "repair_prefix.py"),
                    str(original), str(generated)], check=True)
    need(generated.read_bytes() == candidate.read_bytes(), "deterministic repair differs")

    # Independently reconstruct the ten specified line edits and a single inert docstring.
    old = original.read_text().splitlines(keepends=True)
    new = candidate.read_text().splitlines(keepends=True)
    need(old[:3] == new[:3] and new[3] == "/-!\n", "imports or docstring boundary")
    end = new.index("-/\n", 4)
    need(new[end + 1] == "\n" and not any("/-" in line or "-/" in line
         for line in new[4:end]), "docstring contains extra comment boundaries")
    need(len(manifest["edits"]) == 10, "unexpected repair count")
    for edit in manifest["edits"]:
        at = edit["original_line"] - 1
        need(old[at].count(edit["before"]) == 1, "nonunique manifest edit")
        old[at] = old[at].replace(edit["before"], edit["after"], 1)
    old.insert(3, "".join(new[3:end + 2]))
    need("".join(old) == "".join(new), "changes outside the reviewed minimal patch")
    need(new[0] == "import " + MODULE + "\n", "canonical import")
    need("theorem OMA.solution" not in "".join(new), "not a conditional prefix")
    for name in NAMES:
        need(new.count("#print axioms " + name + "\n") == 1, "audit line " + name)
    shutil.copyfile(candidate, RESULT / (TARGET + ".lean"))
    shutil.copyfile(HARNESS / REL / "repair.json", RESULT / "repair.json")
    shutil.copyfile(HARNESS / REL / "repair_prefix.py", RESULT / "repair_prefix.py")
    patch = "".join(difflib.unified_diff(original.read_text().splitlines(True), new,
                     fromfile="archived/H3Bridge.lean", tofile="lemmas/H3Prefix0366.lean"))
    (RESULT / "minimal-repair.patch").write_text(patch)
    write_json("source-binding.json", {
        "session_id": "sess-20261211-2239-0366",
        "harness_commit": git(HARNESS, "rev-parse", "HEAD"),
        "archive_commit": ARCHIVE_COMMIT, "original_sha256": ORIGINAL_SHA,
        "candidate_sha256": CANDIDATE_SHA, "repair_sha256": sha(HARNESS / REL / "repair_prefix.py"),
        "manifest_sha256": sha(HARNESS / REL / "repair.json"),
        "driver_sha256": sha(HARNESS / REL / "check.py"),
        "patch_sha256": sha(RESULT / "minimal-repair.patch"),
        "exact_boolean_verifiers_evaluated": False, "stock_verdict": None})


def prepare():
    need(sha(RESULT / (TARGET + ".lean")) == CANDIDATE_SHA, "verified input changed")
    zpath = ROOT / "verified-setup.zip"
    subprocess.run([sys.executable, "-I", str(ARCHIVE / "setup/reassemble.py"), str(zpath)], check=True)
    reader = runpy.run_path(str(ARCHIVE / "setup-audit.py"))
    packet = reader["audit"](zpath, json.loads((ARCHIVE / "setup/metadata.json").read_text()))
    need(packet == json.loads((ARCHIVE / "setup/receipt.json").read_text()), "native setup identity")
    write_json("setup-authentication.json", packet)
    pins = reader["pins"]
    need(git(FORMAL, "rev-parse", "HEAD") == pins["formal_commit"], "formal-conjectures pin")
    for name, revision in pins["packages"].items():
        repo = FORMAL / ".lake/packages" / name
        need(git(repo, "rev-parse", "HEAD") == revision, "package pin: " + name)
        subprocess.run(["git", "-C", str(repo), "diff", "--quiet", "HEAD", "--", "*.lean"], check=True)
    subprocess.run(["git", "-C", str(FORMAL), "diff", "--quiet", "HEAD", "--", "*.lean"], check=True)
    version = subprocess.check_output(["lean", "--version"], text=True)
    need(pins["lean_commit"] in version and "4.33.1" in version, "Lean compiler pin")
    (RESULT / "lean-version.txt").write_text(version)
    write_json("dependency-pins.json", pins)
    with zipfile.ZipFile(zpath) as archive:
        manifest = json.loads(archive.read("setup-manifest.json"))["payload_files"]
        paths = {p for p in manifest if p.startswith("formal/OMAReductions/") or
                 p.startswith("formal/.lake/build/") or p == "formal/lakefile.toml"}
        need(len(paths) == 82, "canonical restore inventory")
        with archive.open("setup-payload.tar") as stream, tarfile.open(fileobj=stream, mode="r|") as tar:
            for member in tar:
                if member.name not in paths:
                    continue
                dest = ROOT / member.name
                need(member.isfile() and not dest.is_symlink() and
                     dest.resolve().is_relative_to(FORMAL.resolve()), "unsafe archive path")
                dest.parent.mkdir(parents=True, exist_ok=True)
                if member.name == "formal/lakefile.toml":
                    need(dest.read_bytes() == subprocess.check_output(
                         ["git", "-C", str(FORMAL), "show", "HEAD:lakefile.toml"]), "initial lakefile")
                else:
                    need(not dest.exists(), "preexisting canonical artifact")
                with tar.extractfile(member) as inp, dest.open("wb") as out:
                    shutil.copyfileobj(inp, out)
                need(sha(dest) == manifest[member.name]["sha256"], "restored byte identity")
                paths.remove(member.name)
        need(not paths, "incomplete canonical restore")
    write_json("setup-payload-manifest.json", manifest)
    shutil.copyfile(RESULT / (TARGET + ".lean"), FORMAL / (TARGET + ".lean"))


def command(name, argv, seconds, env=None):
    records_path = RESULT / "commands.json"
    records = json.loads(records_path.read_text()) if records_path.exists() else []
    need(not any(record["name"] == name for record in records), "duplicate command stage")
    out, err, stats = [RESULT / (name + "." + suffix) for suffix in ["stdout", "stderr", "resources"]]
    actual = ["/usr/bin/time", "-v", "-o", str(stats), "timeout", "--kill-after=30s", str(seconds) + "s", *argv]
    start = time.monotonic()
    with out.open("wb") as stdout, err.open("wb") as stderr:
        result = subprocess.run(actual, cwd=FORMAL, env=env, stdout=stdout, stderr=stderr)
    records.append({"name": name, "cmd": argv, "executed_argv": actual, "cwd": str(FORMAL),
                    "exit": result.returncode, "seconds": time.monotonic() - start,
                    "stdout": sha(out), "stderr": sha(err), "resources": sha(stats),
                    "LEAN_PATH": (env or os.environ).get("LEAN_PATH")})
    write_json("commands.json", records)
    print(json.dumps(records[-1]), flush=True)
    if result.returncode:
        print(out.read_text(errors="replace")[-16000:], err.read_text(errors="replace")[-3000:], flush=True)
    need(result.returncode == 0, name + " exited " + str(result.returncode))
    return records


def build():
    command("warm", ["lake", "build", MODULE], 1800)
    problem = FORMAL / ".lake/build/lib/lean/FormalConjectures/ErdosProblems/1052.olean"
    need(problem.is_file() and problem.stat().st_size > 0, "actual FC1052 object missing")
    command("no-build", ["lake", "--no-build", "--no-cache", "build", MODULE], 300)
    manifest = json.loads((RESULT / "setup-payload-manifest.json").read_text())
    native = sorted((FORMAL / ".lake/build/lib/lean/OMAReductions").glob("*.olean"))
    need(len(native) == 9, "canonical object count")
    for path in native:
        need(sha(path) == manifest[str(path.relative_to(ROOT))]["sha256"], "canonical object changed")
    native += sorted(problem.parent.glob("1052.olean*"))
    rows = [{"path": str(p.relative_to(FORMAL)), "bytes": p.stat().st_size, "sha256": sha(p)} for p in native]
    write_json("native-imports.json", rows)
    with tarfile.open(RESULT / "native-imports.tar.gz", "w:gz") as archive:
        for path in native:
            archive.add(path, arcname=str(path.relative_to(FORMAL)), recursive=False)


def run():
    need(sha(FORMAL / (TARGET + ".lean")) == CANDIDATE_SHA == sha(RESULT / (TARGET + ".lean")), "source changed")
    need(not (FORMAL / (TARGET + ".olean")).exists(), "preexisting candidate object")
    env = dict(os.environ)
    lake_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=FORMAL, text=True).strip()
    env["LEAN_PATH"] = lake_path + os.pathsep + str(FORMAL)
    command("compile", ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json",
                        "-o", TARGET + ".olean", TARGET + ".lean"], 1200, env)
    messages = [json.loads(line) for line in (RESULT / "compile.stdout").read_text().splitlines() if line.strip()]
    need(not any(m.get("severity") in {"error", "warning"} for m in messages), "strict compiler diagnostics")
    need((RESULT / "compile.stderr").read_bytes() == b"", "compiler standard error")
    source_lines = (FORMAL / (TARGET + ".lean")).read_text().splitlines()
    reports = []
    for name in NAMES:
        line = source_lines.index("#print axioms " + name) + 1
        matched = [m for m in messages if m.get("severity") == "information" and
                   m.get("data", "").startswith("'" + name + "' ") and
                   Path(m.get("fileName", "")).name == TARGET + ".lean" and
                   m.get("pos", {}).get("line") == line and m.get("pos", {}).get("column") == 0]
        need(len(matched) == 1, "named audit count: " + name)
        report = " ".join(matched[0]["data"].split())
        if report != "'" + name + "' does not depend on any axioms":
            match = re.fullmatch("'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", report)
            need(match and {x.strip() for x in match[1].split(",") if x.strip()} <= ALLOWED_AXIOMS,
                 "forbidden axiom: " + report)
        reports.append(report)
    records = command("kernel", ["leanchecker", "-v", TARGET], 1200, env)
    need((RESULT / "kernel.stderr").read_bytes() == b"", "kernel standard error")
    need("replaying " + TARGET in (RESULT / "kernel.stdout").read_text().splitlines(), "kernel replay marker")
    objects = []
    for path in sorted(FORMAL.glob(TARGET + ".olean*")):
        shutil.copyfile(path, RESULT / path.name)
        objects.append({"path": path.name, "bytes": path.stat().st_size, "sha256": sha(path)})
    need(any(row["path"] == TARGET + ".olean" for row in objects), "candidate object missing")
    write_json("prefix.json", {
        "session_id": "sess-20261211-2239-0366", "diagnostic": "conditional prefix only; not a solution",
        "proof_prefix_sha256": CANDIDATE_SHA, "objects": objects, "commands": records,
        "axioms": reports, "warnings": 0, "strict_warning_check": True, "synchronous_elaboration": True,
        "source_binding_sha256": sha(RESULT / "source-binding.json"),
        "native_imports_sha256": sha(RESULT / "native-imports.json"),
        "native_objects_archive_sha256": sha(RESULT / "native-imports.tar.gz"),
        "exact_boolean_verifiers_evaluated": False, "stock_verdict": None})
    print((RESULT / "prefix.json").read_text(), flush=True)


if __name__ == "__main__":
    need(__debug__, "do not run optimized Python")
    modes = {"source": source, "prepare": prepare, "build": build, "check": run}
    if len(sys.argv) != 2 or sys.argv[1] not in modes:
        raise SystemExit("usage: check.py source|prepare|build|check")
    modes[sys.argv[1]]()
