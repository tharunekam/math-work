#!/usr/bin/env python3
"""Strict source-bound E358 counting replay; never a registered stock verdict."""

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
REL = Path("verification/erdos358/session-a0bd")
BASE = "d05125657621bfce2c8e623f671b22333ce5a994"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
DEPENDENCIES = {
    "PrimeBlockInjection": {"path": "lemmas/E358Surrogate0366/PrimeBlockInjection.lean", "blob": "e5f847e62a67c21e0ccbe35fed61e0a8f599a804"},
    "PrimeBlockUpper": {"path": "lemmas/E358Surrogate0366/PrimeBlockUpper.lean", "blob": "34b1da1097b16ae4d5e8bcb0931bb92943a89ee6"},
    "E358Collision0366": {"path": "lemmas/E358Collision0366.lean", "blob": "51cb6a6f8e7d6bcb930332dbcf733878d73d39fd"},
}
MODULES = ["PrimeBlockInjection", "PrimeBlockUpper", "E358Collision0366", "E358A0bd.FirstMoment", "E358A0bd.ShortCollisions", "E358A0bd.ExpectedTypes"]
NAMES = {
    "PrimeBlockInjection": ["Erdos358PrimeBlocks." + n for n in
        ["total", "blocks", "weight_le_endpoint", "endpoint_mem", "sum_div_le_card"]],
    "PrimeBlockUpper": ["Erdos358PrimeBlocks." + n for n in
        ["odd_prime_gap", "odd_prime_span", "block_weight_lower", "card_le_odd_prime_counting_sum", "card_le_prime_counting_sum"]],
    "E358Collision0366": ["Erdos358PrimeBlocks." + n for n in
        ["separated_length_lt", "total_mod_two", "block_weight_mod_two", "separated_length_gap"]],
    "E358A0bd.FirstMoment": ["Erdos358PrimeBlocks.blocks_eventually_le_eight_mul"],
    "E358A0bd.ShortCollisions": ["Erdos358PrimeBlocks." + n for n in
        ["separatedShort", "short_separated_card_le", "short_separated_eventually_linear"]],
    "E358A0bd.ExpectedTypes": ["E358A0bdExpected." + n for n in
        ["separated_short_definition", "block_count", "short_count", "uniform_short_count"]],
}


def module_file(name, suffix=".lean"):
    return Path(*name.split(".")).with_suffix(suffix)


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
    need(manifest["session_id"] == "sess-20261211-2244-a0bd", "manifest session")
    need(manifest["baseline_commit"] == BASE, "manifest baseline")
    need(manifest["registered_H2_proved"] is False and manifest["stock_verdict"] is None, "scope boundary")
    need([row["module"] for row in manifest["sources"]] == MODULES, "module order")
    need(manifest["audit_names"] == NAMES, "audit name inventory")
    copies = []
    preceding = set()
    for row in manifest["sources"]:
        name = row["module"]
        candidate = HARNESS / row["candidate_path"]
        need(sha(candidate) == row["candidate_sha256"], "candidate hash: " + name)
        need(candidate.stat().st_size == row["candidate_bytes"], "candidate size: " + name)
        need(git(HARNESS, "rev-parse", "HEAD:" + row["candidate_path"]) == row["candidate_blob"], "candidate Git blob: " + name)
        if name in DEPENDENCIES:
            fixed = DEPENDENCIES[name]
            original = BASELINE / fixed["path"]
            need(row["origin"] == "immutable_dependency", "dependency origin")
            need(row["original_commit"] == BASE and row["original_blob"] == fixed["blob"] and
                 row["original_path"] == fixed["path"], "dependency manifest identity")
            need(git(BASELINE, "rev-parse", "HEAD:" + fixed["path"]) == fixed["blob"], "original dependency Git blob")
            need(candidate.read_bytes() == original.read_bytes(), "immutable dependency changed")
        else:
            need(row["origin"] in {"new_component", "independent_contracts"}, "unexpected source origin")
        text = candidate.read_text()
        need(not re.search(r"\b(?:sorry|admit|axiom)\b", text), "placeholder/custom axiom in " + name)
        need(not re.search(r"^\s*(?:unsafe|opaque|#eval|#print)\b", text, re.M), "unsupported command in " + name)
        imports = [line for line in text.splitlines() if line.startswith("import ")]
        need(imports == row["imports"], "frozen imports: " + name)
        for line in imports:
            for imported in line.split()[1:]:
                need(imported == "Mathlib" or imported.startswith("Mathlib.") or imported in preceding,
                     "unreviewed or forward import: " + imported)
        need(public_names(text) == [n.rsplit(".", 1)[1] for n in NAMES[name]], "unaudited public declaration: " + name)
        rel = module_file(name)
        (STAGE / rel).parent.mkdir(parents=True, exist_ok=True)
        (RESULT / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(candidate, STAGE / rel)
        shutil.copyfile(candidate, RESULT / rel)
        audit_name = "Audit_" + name.replace(".", "_")
        audit = "import " + name + "\n\n" + "\n".join("#print axioms " + n for n in NAMES[name]) + "\n"
        (STAGE / (audit_name + ".lean")).write_text(audit)
        (RESULT / (audit_name + ".lean")).write_text(audit)
        copies.append({**row, "public_names": NAMES[name],
                       "audit_source_sha256": sha(STAGE / (audit_name + ".lean")),
                       "baseline_signature_comparison": "identical immutable bytes" if name in DEPENDENCIES else None})
        preceding.add(name)
    shutil.copyfile(HARNESS / REL / "source-bindings.json", RESULT / "source-bindings.json")
    shutil.copyfile(HARNESS / REL / "check.py", RESULT / "check.py")
    write("source-authentication.json", {
        "session_id": "sess-20261211-2244-a0bd", "harness_commit": git(HARNESS, "rev-parse", "HEAD"),
        "baseline_commit": BASE, "sources": copies, "driver_sha256": sha(HARNESS / REL / "check.py"),
        "manifest_sha256": sha(HARNESS / REL / "source-bindings.json"), "audit_names": NAMES,
        "scope": "linear first moment and bounded-short-side collision count only", "registered_H2_proved": False,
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
        for source_path in [STAGE / module_file(name), RESULT / module_file(name), HARNESS / row["candidate_path"]]:
            need(sha(source_path) == row["candidate_sha256"], "source changed: " + str(source_path))
        need(not (STAGE / module_file(name, ".olean")).exists(), "preexisting candidate object")
        audit_name = "Audit_" + name.replace(".", "_")
        need(sha(STAGE / (audit_name + ".lean")) == row["audit_source_sha256"], "audit source changed")
        out, err = command(name + "-compile", ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json",
                              "-o", str(module_file(name, ".olean")), str(module_file(name))], 600, env)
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
        for path in sorted((STAGE / module_file(name)).parent.glob(module_file(name).stem + ".olean*")):
            relative = path.relative_to(STAGE)
            shutil.copyfile(path, RESULT / relative)
            objects.append({"path": str(relative), "bytes": path.stat().st_size, "sha256": sha(path)})
        need(any(p["path"] == str(module_file(name, ".olean")) for p in objects), "missing object")
        results.append({"module": name, "status": "ACCEPTED_RESEARCH", "source_sha256": row["candidate_sha256"],
                        "objects": objects, "axioms": axioms, "warnings": 0,
                        "strict_warning_check": True, "synchronous_elaboration": True, "independent_kernel": True})
        write("module-results.json", {"status": "IN_PROGRESS", "modules": results, "stock_verdict": None, "registered_H2_proved": False})
    write("module-results.json", {"session_id": "sess-20261211-2244-a0bd", "status": "ACCEPTED_RESEARCH",
          "modules": results, "source_authentication_sha256": sha(RESULT / "source-authentication.json"),
          "runtime_pins_sha256": sha(RESULT / "runtime-pins.json"), "stock_verdict": None,
          "registered_H2_proved": False, "scope": "linear first moment and bounded-short-side collision count only"})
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
