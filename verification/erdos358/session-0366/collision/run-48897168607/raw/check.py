#!/usr/bin/env python3
"""Strict source-bound collision component replay; never a registered stock verdict."""

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path.cwd()
HARNESS, BASELINE, FORMAL, STAGE, RESULT = [ROOT / p for p in ["harness", "baseline", "formal", "stage", "result"]]
REL = Path("verification/erdos358/session-0366/collision")
BASE = "effe35af06ac2e01ac83f4a57ce2153e4d4f18fa"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
INJECTION_BLOB = "e5f847e62a67c21e0ccbe35fed61e0a8f599a804"
INJECTION_SHA = "a9af86239760b5259bc40765d1a9eced8f3668e43c425077607a6168be552560"
INJECTION_PATH = "research/math-fleet/workers/w9061630/research/PrimeBlockInjection.lean"
MODULES = ["PrimeBlockInjection", "E358Collision0366", "ExpectedTypes"]
NAMES = {
    "PrimeBlockInjection": ["Erdos358PrimeBlocks." + n for n in
        ["total", "blocks", "weight_le_endpoint", "endpoint_mem", "sum_div_le_card"]],
    "E358Collision0366": ["Erdos358PrimeBlocks." + n for n in
        ["separated_length_lt", "total_mod_two", "block_weight_mod_two", "separated_length_gap"]],
    "ExpectedTypes": ["E358Collision0366Expected." + n for n in
        ["separated_length_lt", "total_mod_two", "block_weight_mod_two", "separated_length_gap"]],
}
IMPORTS = {"PrimeBlockInjection": ["import Mathlib"], "E358Collision0366": ["import PrimeBlockInjection"],
           "ExpectedTypes": ["import E358Collision0366"]}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write(name, data):
    (RESULT / name).write_text(json.dumps(data, indent=2) + "\n")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def public_names(text):
    pattern = r"(?m)^(?P<mods>(?:(?:private|noncomputable)\s+)*)(?:theorem|lemma|def)\s+(?P<name>[A-Za-z0-9_'.]+)\b"
    return [m["name"] for m in re.finditer(pattern, text) if "private" not in m["mods"].split()]


def source():
    RESULT.mkdir(exist_ok=True)
    STAGE.mkdir(exist_ok=True)
    need(git(BASELINE, "rev-parse", "HEAD") == BASE, "baseline commit")
    manifest = json.loads((HARNESS / REL / "source-bindings.json").read_text())
    need(manifest["baseline_commit"] == BASE, "manifest baseline")
    need(manifest["registered_H2_proved"] is False and manifest["stock_verdict"] is None, "scope boundary")
    need([row["module"] for row in manifest["sources"]] == MODULES, "module order")
    need(manifest["audit_names"] == NAMES, "audit name inventory")
    original = BASELINE / INJECTION_PATH
    need(sha(original) == INJECTION_SHA and git(BASELINE, "rev-parse", "HEAD:" + INJECTION_PATH) == INJECTION_BLOB,
         "immutable injection source")
    copies = []
    for row in manifest["sources"]:
        name = row["module"]
        candidate = HARNESS / row["candidate_path"]
        need(sha(candidate) == row["candidate_sha256"], "candidate hash: " + name)
        need(candidate.stat().st_size == row["candidate_bytes"], "candidate size: " + name)
        if name == "PrimeBlockInjection":
            need(row["original_commit"] == BASE and row["original_blob"] == INJECTION_BLOB and
                 row["original_sha256"] == INJECTION_SHA and row["original_path"] == INJECTION_PATH,
                 "injection manifest identity")
            need(candidate.read_bytes() == original.read_bytes(), "immutable dependency was changed")
        else:
            need(row["origin"] in {"new_component", "independent_contracts"}, "unexpected source origin")
        text = candidate.read_text()
        need(not re.search(r"\b(?:sorry|admit|axiom)\b", text), "placeholder/custom axiom in " + name)
        need(not re.search(r"^\s*(?:unsafe|opaque|#eval|#print)\b", text, re.M), "unsupported command in " + name)
        need([line for line in text.splitlines() if line.startswith("import ")] == IMPORTS[name], "imports: " + name)
        need(public_names(text) == [n.rsplit(".", 1)[1] for n in NAMES[name]], "unaudited public declaration: " + name)
        shutil.copyfile(candidate, STAGE / (name + ".lean"))
        shutil.copyfile(candidate, RESULT / (name + ".lean"))
        audit = "import " + name + "\n\n" + "\n".join("#print axioms " + n for n in NAMES[name]) + "\n"
        (STAGE / ("Audit_" + name + ".lean")).write_text(audit)
        (RESULT / ("Audit_" + name + ".lean")).write_text(audit)
        copies.append({**row, "public_names": NAMES[name],
                       "audit_source_sha256": sha(STAGE / ("Audit_" + name + ".lean")),
                       "baseline_signature_comparison": "identical immutable bytes" if name == "PrimeBlockInjection" else None})
    shutil.copyfile(HARNESS / REL / "source-bindings.json", RESULT / "source-bindings.json")
    shutil.copyfile(HARNESS / REL / "check.py", RESULT / "check.py")
    write("source-authentication.json", {
        "session_id": "sess-20261211-2239-0366", "harness_commit": git(HARNESS, "rev-parse", "HEAD"),
        "baseline_commit": BASE, "sources": copies, "driver_sha256": sha(HARNESS / REL / "check.py"),
        "manifest_sha256": sha(HARNESS / REL / "source-bindings.json"), "audit_names": NAMES,
        "scope": "individual separated-collision length constraints only", "registered_H2_proved": False,
        "stock_verdict": None})


def command(name, argv, seconds, env):
    records_file = RESULT / "commands.json"
    records = json.loads(records_file.read_text()) if records_file.exists() else []
    need(not any(row["name"] == name for row in records), "duplicate command name")
    out, err, resources = [RESULT / (name + "." + suffix) for suffix in ["stdout", "stderr", "resources"]]
    executed = ["/usr/bin/time", "-v", "-o", str(resources), "timeout", "--kill-after=30s", str(seconds) + "s", *argv]
    start = time.monotonic()
    with out.open("wb") as stdout, err.open("wb") as stderr:
        proc = subprocess.run(executed, cwd=STAGE, env=env, stdout=stdout, stderr=stderr)
    record = {"name": name, "argv": argv, "executed_argv": executed, "cwd": str(STAGE),
              "exit_code": proc.returncode, "seconds": time.monotonic() - start,
              "stdout_sha256": sha(out), "stderr_sha256": sha(err), "resources_sha256": sha(resources),
              "LEAN_PATH": env["LEAN_PATH"]}
    records.append(record)
    write("commands.json", records)
    print(json.dumps(record), flush=True)
    if proc.returncode:
        print(out.read_text(errors="replace")[-20000:], err.read_text(errors="replace")[-4000:], flush=True)
    need(proc.returncode == 0, name + " returned " + str(proc.returncode))
    return out, err


def diagnostics(out, err):
    need(err.read_bytes() == b"", "compiler stderr")
    messages = [json.loads(line) for line in out.read_text().splitlines() if line.strip()]
    need(not any(row.get("severity") in {"warning", "error"} for row in messages), "strict compiler diagnostic")
    return messages


def check():
    binding = json.loads((RESULT / "source-authentication.json").read_text())
    need(sha(HARNESS / REL / "check.py") == binding["driver_sha256"], "driver changed")
    need(sha(HARNESS / REL / "source-bindings.json") == binding["manifest_sha256"], "manifest changed")
    need(git(FORMAL, "rev-parse", "HEAD") == FC, "Formal Conjectures pin")
    committed_manifest = subprocess.check_output(["git", "-C", str(FORMAL), "show", "HEAD:lake-manifest.json"])
    need((FORMAL / "lake-manifest.json").read_bytes() == committed_manifest, "committed package manifest changed")
    packages = json.loads(committed_manifest)["packages"]
    actual_packages = {}
    for package in packages:
        repo = FORMAL / ".lake/packages" / package["name"]
        actual_packages[package["name"]] = git(repo, "rev-parse", "HEAD")
        need(actual_packages[package["name"]] == package["rev"], "package revision: " + package["name"])
        subprocess.run(["git", "-C", str(repo), "diff", "--quiet", "HEAD", "--", "*.lean", "lean-toolchain", "lake-manifest.json"], check=True)
    need(actual_packages["mathlib"] == MATHLIB, "Mathlib pin")
    subprocess.run(["git", "-C", str(FORMAL), "diff", "--quiet", "HEAD", "--", "*.lean", "lean-toolchain", "lakefile.toml"], check=True)
    version = subprocess.check_output(["lean", "--version"], text=True)
    need(LEAN in version and "4.33.1" in version, "compiler version")
    raw_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=FORMAL, text=True).strip()
    absolute_path = [str((FORMAL / part).resolve()) if not Path(part).is_absolute() else part
                     for part in raw_path.split(os.pathsep) if part]
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([*absolute_path, str(STAGE)])
    env["LEAN_NUM_THREADS"] = "1"
    write("runtime-pins.json", {"formal_conjectures": FC, "mathlib": MATHLIB, "lean_version": version.strip(),
          "lean_sha256": sha(Path(shutil.which("lean"))), "leanchecker_sha256": sha(Path(shutil.which("leanchecker"))),
          "lake_manifest_sha256": sha(FORMAL / "lake-manifest.json"), "packages": actual_packages})
    results = []
    write("module-results.json", {"status": "IN_PROGRESS", "modules": results, "stock_verdict": None, "registered_H2_proved": False})
    for row in binding["sources"]:
        name = row["module"]
        for source_path in [STAGE / (name + ".lean"), RESULT / (name + ".lean"), HARNESS / row["candidate_path"]]:
            need(sha(source_path) == row["candidate_sha256"], "source changed: " + str(source_path))
        need(not (STAGE / (name + ".olean")).exists(), "preexisting candidate object")
        audit_name = "Audit_" + name
        need(sha(STAGE / (audit_name + ".lean")) == row["audit_source_sha256"], "audit source changed")
        out, err = command(name + "-compile", ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json",
                              "-o", name + ".olean", name + ".lean"], 600, env)
        diagnostics(out, err)
        out, err = command(name + "-axioms", ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json",
                              audit_name + ".lean"], 300, env)
        messages = diagnostics(out, err)
        audit_lines = (STAGE / (audit_name + ".lean")).read_text().splitlines()
        axioms = []
        for full in NAMES[name]:
            line = audit_lines.index("#print axioms " + full) + 1
            reports = [m for m in messages if m.get("severity") == "information" and
                       m.get("data", "").startswith("'" + full + "' ") and
                       Path(m.get("fileName", "")).name == audit_name + ".lean" and
                       m.get("pos", {}).get("line") == line and m.get("pos", {}).get("column") == 0]
            need(len(reports) == 1, "named axiom report: " + full)
            text = " ".join(reports[0]["data"].split())
            if text == "'" + full + "' does not depend on any axioms":
                used = []
            else:
                match = re.fullmatch("'" + re.escape(full) + r"' depends on axioms: \[([^\]]*)\]", text)
                need(match is not None, "unrecognized axiom report")
                used = [v.strip() for v in match[1].split(",") if v.strip()]
                need(set(used) <= ALLOWED, "forbidden axioms: " + text)
            axioms.append({"name": full, "axioms": used, "report": text, "line": line})
        out, err = command(name + "-kernel", ["leanchecker", "-v", name], 600, env)
        need(err.read_bytes() == b"", "kernel stderr: " + name)
        need("replaying " + name in out.read_text().splitlines(), "kernel replay marker: " + name)
        objects = []
        for path in sorted(STAGE.glob(name + ".olean*")):
            shutil.copyfile(path, RESULT / path.name)
            objects.append({"path": path.name, "bytes": path.stat().st_size, "sha256": sha(path)})
        need(any(p["path"] == name + ".olean" for p in objects), "missing object")
        results.append({"module": name, "status": "ACCEPTED_RESEARCH", "source_sha256": row["candidate_sha256"],
                        "objects": objects, "axioms": axioms, "warnings": 0,
                        "strict_warning_check": True, "synchronous_elaboration": True, "independent_kernel": True})
        write("module-results.json", {"status": "IN_PROGRESS", "modules": results, "stock_verdict": None, "registered_H2_proved": False})
    write("module-results.json", {"session_id": "sess-20261211-2239-0366", "status": "ACCEPTED_RESEARCH",
          "modules": results, "source_authentication_sha256": sha(RESULT / "source-authentication.json"),
          "runtime_pins_sha256": sha(RESULT / "runtime-pins.json"), "stock_verdict": None,
          "registered_H2_proved": False, "scope": "individual separated-collision length constraints only"})
    print((RESULT / "module-results.json").read_text(), flush=True)


def artifact_manifest():
    if RESULT.exists():
        entries = [{"path": str(p.relative_to(RESULT)), "bytes": p.stat().st_size, "sha256": sha(p)}
                   for p in sorted(RESULT.rglob("*")) if p.is_file() and p.name != "artifact-manifest.json"]
        write("artifact-manifest.json", {"files": entries})


if __name__ == "__main__":
    need(__debug__, "optimized Python is not supported")
    try:
        mode = sys.argv[1] if len(sys.argv) == 2 else ""
        need(mode in {"source", "check"}, "usage: check.py source|check")
        {"source": source, "check": check}[mode]()
    except Exception as error:
        if RESULT.exists():
            write("failure.json", {"mode": mode, "exception": type(error).__name__, "message": str(error)})
        raise
    finally:
        artifact_manifest()
