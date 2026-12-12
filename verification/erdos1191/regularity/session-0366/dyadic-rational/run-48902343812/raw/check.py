#!/usr/bin/env python3
"""Strict source-bound rational dyadic bridge replay; never a registered stock verdict."""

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
REL = Path("verification/erdos1191/regularity/session-0366/dyadic-rational")
BASE = "b88a43d7221b16a418e3092a1d6753304579b126"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
DEPENDENCY_BLOB = "29e85b3b5d037d3148192426fa0a17759300ebae"
DEPENDENCY_SHA = "f2dfae58cdc9171bd3ae6766e64e5438c44caf5098cfe68f3ebe394d685499a3"
DEPENDENCY_PATH = "lemmas/DyadicShellIdentity7759.lean"
MODULES = ["DyadicShellIdentity7759", "DyadicRationalShell0366", "ExpectedTypes"]
DEPENDENCY_PUBLIC = [
    ("def", "sumThrough"),
    ("theorem", "sumThrough_zero"), ("theorem", "sumThrough_succ"),
    ("theorem", "sumThrough_congr"), ("theorem", "sumThrough_mul"),
    ("def", "weightedPrefix"), ("theorem", "weightedPrefix_zero"),
    ("theorem", "weightedPrefix_succ"), ("theorem", "weightedPrefix_split"),
    ("def", "cumulative"), ("def", "increment"), ("def", "shell"),
    ("theorem", "cumulative_eq_weightedPrefix"), ("theorem", "cumulative_eq_sum"),
    ("theorem", "shell_eq_cumulative_increments"), ("theorem", "shell_eq_weightedPrefix"),
    ("theorem", "shell_eq_increment_sum"), ("theorem", "shell_eq_difference_sum"),
    ("theorem", "shell_identity_of_steps"), ("theorem", "shell_identity"),
    ("theorem", "endpoint_le_cumulative"), ("theorem", "shell_le_cumulative"),
    ("theorem", "cumulative_le_twice_shell"), ("theorem", "two_sided"),
    ("theorem", "cumulative_step_le"), ("theorem", "shell_step_le"),
    ("theorem", "zero_profile"), ("theorem", "shell_eq_zero_iff"),
]
COMPONENT_PUBLIC = [("theorem", n) for n in [
    "cumulative_rat_eq_sum", "shell_rat_eq_difference_sum", "shell_rat_identity", "shell_rat_band_difference"]]
PUBLIC = {"DyadicShellIdentity7759": DEPENDENCY_PUBLIC,
          "DyadicRationalShell0366": COMPONENT_PUBLIC, "ExpectedTypes": COMPONENT_PUBLIC}
NAMES = {name: [("DyadicRationalShell0366Expected" if name == "ExpectedTypes" else name) + "." + n
                for _, n in PUBLIC[name]] for name in MODULES}
ORIGINAL_PRINT_NAMES = ["DyadicShellIdentity7759." + n for n in [
    "sumThrough_zero", "sumThrough_succ", "sumThrough_congr", "sumThrough_mul",
    "weightedPrefix_zero", "weightedPrefix_succ", "weightedPrefix_split", "cumulative_eq_weightedPrefix",
    "shell_eq_cumulative_increments", "shell_eq_weightedPrefix", "cumulative_eq_sum",
    "shell_eq_increment_sum", "shell_eq_difference_sum", "shell_identity_of_steps", "shell_identity",
    "endpoint_le_cumulative", "shell_le_cumulative", "cumulative_le_twice_shell", "two_sided",
    "cumulative_step_le", "shell_step_le", "zero_profile", "shell_eq_zero_iff"]]
ORIGINAL_PRINTS = [{"name": n, "line": 201 + i, "column": 0} for i, n in enumerate(ORIGINAL_PRINT_NAMES)]
IMPORTS = {"DyadicShellIdentity7759": ["import Std"],
           "DyadicRationalShell0366": ["import Mathlib", "import DyadicShellIdentity7759"],
           "ExpectedTypes": ["import DyadicRationalShell0366"]}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXECUTABLE_SHA256 = {
    "lean": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
    "leanchecker": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0",
    "lake": "60330ab6f07dce20f3fa9ebb08e8b984ea9549eac172afeb15d9d2227060e2b3",
}
PACKAGE_REVISIONS = {
    "Cli": "6130a47896ce867c6a4a55373441e59e565bad0f",
    "LeanSearchClient": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
    "Qq": "92c15be17b7caf78c2ad767ec40f89052d908d81",
    "aesop": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
    "batteries": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
    "importGraph": "16f02aa7642864af59f1ff0e384a015994db9118",
    "mathlib": MATHLIB,
    "plausible": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
    "proofwidgets": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
}
LEAN_ARCHIVE_SHA256 = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
LEAN_ARCHIVE_BYTES = 570405234
FC_MANIFEST_SHA256 = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"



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


def public_declarations(text):
    pattern = r"(?m)^(?P<mods>(?:(?:private|noncomputable)\s+)*)(?P<kind>theorem|lemma|def)\s+(?P<name>[A-Za-z0-9_'.]+)\b"
    return [(m["kind"], m["name"]) for m in re.finditer(pattern, text) if "private" not in m["mods"].split()]


def source_prints(text):
    return [{"name": line.removeprefix("#print axioms "), "line": i + 1, "column": 0}
            for i, line in enumerate(text.splitlines()) if line.startswith("#print axioms ")]


def executable_pins():
    actual = {}
    for name, expected in EXECUTABLE_SHA256.items():
        path = shutil.which(name)
        need(path is not None, "missing executable: " + name)
        resolved = Path(path).resolve()
        actual[name] = {"path": str(resolved), "bytes": resolved.stat().st_size, "sha256": sha(resolved)}
        need(actual[name]["sha256"] == expected, "executable hash: " + name)
    return actual


def source():
    RESULT.mkdir(exist_ok=True)
    STAGE.mkdir(exist_ok=True)
    need(git(BASELINE, "rev-parse", "HEAD") == BASE, "baseline commit")
    manifest = json.loads((HARNESS / REL / "source-bindings.json").read_text())
    need(manifest["baseline_commit"] == BASE, "manifest baseline")
    need(manifest["registered_H2_proved"] is False and manifest["stock_verdict"] is None, "scope boundary")
    need([row["module"] for row in manifest["sources"]] == MODULES, "module order")
    need(manifest["audit_names"] == NAMES, "audit name inventory")
    need(manifest["original_prints"] == ORIGINAL_PRINTS, "immutable print inventory")
    need(manifest["package_revisions"] == PACKAGE_REVISIONS, "package pin inventory")
    need(manifest["executable_sha256"] == EXECUTABLE_SHA256, "executable pin inventory")
    need(manifest["formal_conjectures_commit"] == FC and manifest["mathlib_commit"] == MATHLIB and
         manifest["lean_commit"] == LEAN and manifest["lean_archive_sha256"] == LEAN_ARCHIVE_SHA256,
         "toolchain pin inventory")
    original = BASELINE / DEPENDENCY_PATH
    need(sha(original) == DEPENDENCY_SHA and git(BASELINE, "rev-parse", "HEAD:" + DEPENDENCY_PATH) == DEPENDENCY_BLOB,
         "immutable dyadic dependency source")
    copies = []
    for row in manifest["sources"]:
        name = row["module"]
        candidate = HARNESS / row["candidate_path"]
        need(sha(candidate) == row["candidate_sha256"], "candidate hash: " + name)
        need(candidate.stat().st_size == row["candidate_bytes"], "candidate size: " + name)
        if name == "DyadicShellIdentity7759":
            need(row["original_commit"] == BASE and row["original_blob"] == DEPENDENCY_BLOB and
                 row["original_sha256"] == DEPENDENCY_SHA and row["original_path"] == DEPENDENCY_PATH,
                 "dependency manifest identity")
            need(candidate.read_bytes() == original.read_bytes(), "immutable dependency was changed")
        else:
            need(row["origin"] in {"new_component", "independent_contracts"}, "unexpected source origin")
        text = candidate.read_text()
        need(not re.search(r"\b(?:sorry|admit|axiom)\b", text), "placeholder/custom axiom in " + name)
        need(not re.search(r"^\s*(?:unsafe|opaque|#eval)\b", text, re.M), "unsupported command in " + name)
        prints = source_prints(text)
        expected_prints = ORIGINAL_PRINTS if name == "DyadicShellIdentity7759" else []
        need(prints == expected_prints, "exact original print positions: " + name)
        commands = [line for line in text.splitlines() if re.match(r"^\s*#", line)]
        need(commands == ["#print axioms " + p["name"] for p in expected_prints],
             "unsupported source command: " + name)
        need([line for line in text.splitlines() if line.startswith("import ")] == IMPORTS[name], "imports: " + name)
        need(public_declarations(text) == PUBLIC[name], "unaudited public declaration: " + name)
        need(row["public_declarations"] == [{"kind": kind, "name": n} for kind, n in PUBLIC[name]],
             "manifest public declarations: " + name)
        shutil.copyfile(candidate, STAGE / (name + ".lean"))
        shutil.copyfile(candidate, RESULT / (name + ".lean"))
        audit = "import " + name + "\n\n" + "\n".join("#print axioms " + n for n in NAMES[name]) + "\n"
        (STAGE / ("Audit_" + name + ".lean")).write_text(audit)
        (RESULT / ("Audit_" + name + ".lean")).write_text(audit)
        copies.append({**row, "public_names": NAMES[name], "original_prints": prints,
                       "audit_source_sha256": sha(STAGE / ("Audit_" + name + ".lean")),
                       "baseline_signature_comparison": "identical immutable bytes" if name == "DyadicShellIdentity7759" else None})
    shutil.copyfile(HARNESS / REL / "source-bindings.json", RESULT / "source-bindings.json")
    shutil.copyfile(HARNESS / REL / "check.py", RESULT / "check.py")
    write("source-authentication.json", {
        "session_id": "sess-20261211-2239-0366", "harness_commit": git(HARNESS, "rev-parse", "HEAD"),
        "baseline_commit": BASE, "sources": copies, "driver_sha256": sha(HARNESS / REL / "check.py"),
        "manifest_sha256": sha(HARNESS / REL / "source-bindings.json"), "audit_names": NAMES,
        "canonical_snapshot": manifest["canonical_snapshot"], "original_prints": ORIGINAL_PRINTS,
        "scope": "finite rational normalization and shell band identities only", "registered_H2_proved": False,
        "stock_verdict": None})


def command(name, argv, seconds, env, cwd=STAGE):
    records_file = RESULT / "commands.json"
    records = json.loads(records_file.read_text()) if records_file.exists() else []
    need(not any(row["name"] == name for row in records), "duplicate command name")
    out, err, resources = [RESULT / (name + "." + suffix) for suffix in ["stdout", "stderr", "resources"]]
    executed = ["/usr/bin/time", "-v", "-o", str(resources), "timeout", "--kill-after=30s", str(seconds) + "s", *argv]
    started_utc = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    start = time.monotonic()
    with out.open("wb") as stdout, err.open("wb") as stderr:
        proc = subprocess.run(executed, cwd=cwd, env=env, stdout=stdout, stderr=stderr)
    record = {"name": name, "argv": argv, "executed_argv": executed, "cwd": str(cwd), "started_utc": started_utc, "timeout_seconds": seconds,
              "exit_code": proc.returncode, "seconds": time.monotonic() - start,
              "stdout_sha256": sha(out), "stderr_sha256": sha(err), "resources_sha256": sha(resources),
              "LEAN_PATH": env.get("LEAN_PATH")}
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
    need(all(row.get("severity") == "information" for row in messages), "strict compiler diagnostic")
    return messages


def axiom_reports(messages, filename, declarations):
    need(len(messages) == len(declarations), "unexpected informational output: " + filename)
    reports = []
    for target in declarations:
        full, line = target["name"], target["line"]
        matching = [m for m in messages if m.get("severity") == "information" and
                    m.get("data", "").startswith("'" + full + "' ") and
                    Path(m.get("fileName", "")).name == filename and
                    m.get("pos", {}).get("line") == line and
                    m.get("pos", {}).get("column") == target["column"]]
        need(len(matching) == 1, "named axiom report: " + full)
        text = " ".join(matching[0]["data"].split())
        if text == "'" + full + "' does not depend on any axioms":
            used = []
        else:
            match = re.fullmatch("'" + re.escape(full) + r"' depends on axioms: \[([^\]]*)\]", text)
            need(match is not None, "unrecognized axiom report: " + text)
            used = [v.strip() for v in match[1].split(",") if v.strip()]
            need(set(used) <= ALLOWED, "forbidden axioms: " + text)
        reports.append({"name": full, "axioms": used, "report": text, "line": line, "column": target["column"]})
    return reports


def setup():
    """Hosted-only setup; download, extraction and build commands retain raw streams."""
    need("GITHUB_ACTIONS" in os.environ and "GITHUB_PATH" in os.environ, "setup requires hosted workflow")
    need(git(FORMAL, "rev-parse", "HEAD") == FC, "Formal Conjectures setup pin")
    need(sha(FORMAL / "lake-manifest.json") == FC_MANIFEST_SHA256, "package manifest setup hash")
    runtime = Path(os.environ["RUNNER_TEMP"]) / "e1191-dyadic-rational-0366-runtime"
    runtime.mkdir()
    archive = runtime / "lean-4.33.1-linux.tar.zst"
    env = dict(os.environ)
    command("runtime-download", ["curl", "--fail", "--location", "--retry", "3", "--output", str(archive),
            "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"], 1200, env, ROOT)
    need(archive.stat().st_size == LEAN_ARCHIVE_BYTES and sha(archive) == LEAN_ARCHIVE_SHA256,
         "Lean release archive authentication")
    write("runtime-archive.json", {"bytes": archive.stat().st_size, "sha256": sha(archive)})
    command("runtime-extract", ["tar", "--zstd", "-xf", str(archive), "-C", str(runtime)], 300, env, ROOT)
    archive.unlink()
    bindir = runtime / "lean-4.33.1-linux/bin"
    os.environ["PATH"] = str(bindir) + os.pathsep + os.environ["PATH"]
    env["PATH"] = os.environ["PATH"]
    write("runtime-executables.json", executable_pins())
    out, err = command("runtime-version", ["lean", "--version"], 60, env, ROOT)
    need(LEAN in out.read_text() and "4.33.1" in out.read_text() and err.read_bytes() == b"", "compiler setup version")
    command("mathlib-cache", ["lake", "exe", "cache", "get"], 2400, env, FORMAL)
    need(git(FORMAL / ".lake/packages/mathlib", "rev-parse", "HEAD") == MATHLIB, "Mathlib setup pin")
    with Path(os.environ["GITHUB_PATH"]).open("a") as stream:
        stream.write(str(bindir) + "\n")


def check():
    binding = json.loads((RESULT / "source-authentication.json").read_text())
    need(sha(HARNESS / REL / "check.py") == binding["driver_sha256"], "driver changed")
    need(sha(HARNESS / REL / "source-bindings.json") == binding["manifest_sha256"], "manifest changed")
    need(binding["audit_names"] == NAMES and binding["original_prints"] == ORIGINAL_PRINTS,
         "bound audit inventory")
    need(git(FORMAL, "rev-parse", "HEAD") == FC, "Formal Conjectures pin")
    need(sha(FORMAL / "lake-manifest.json") == FC_MANIFEST_SHA256, "pinned package manifest hash")
    executables = executable_pins()
    committed_manifest = subprocess.check_output(["git", "-C", str(FORMAL), "show", "HEAD:lake-manifest.json"])
    need((FORMAL / "lake-manifest.json").read_bytes() == committed_manifest, "committed package manifest changed")
    packages = json.loads(committed_manifest)["packages"]
    need({p["name"]: p["rev"] for p in packages} == PACKAGE_REVISIONS and len(packages) == 9,
         "all nine package revisions")
    shutil.copyfile(FORMAL / "lake-manifest.json", RESULT / "lake-manifest.json")
    shutil.copyfile(FORMAL / "lean-toolchain", RESULT / "lean-toolchain")
    actual_packages = {}
    for package in packages:
        repo = FORMAL / ".lake/packages" / package["name"]
        actual_packages[package["name"]] = git(repo, "rev-parse", "HEAD")
        need(actual_packages[package["name"]] == package["rev"], "package revision: " + package["name"])
        subprocess.run(["git", "-C", str(repo), "diff", "--quiet", "HEAD", "--", "*.lean", "lean-toolchain", "lake-manifest.json"], check=True)
    need(actual_packages == PACKAGE_REVISIONS, "all nine checked package revisions")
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
          "executables": executables, "executable_sha256": EXECUTABLE_SHA256,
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
        messages = diagnostics(out, err)
        compile_axioms = axiom_reports(messages, name + ".lean", row["original_prints"])
        out, err = command(name + "-axioms", ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json",
                              audit_name + ".lean"], 300, env)
        messages = diagnostics(out, err)
        audit_lines = (STAGE / (audit_name + ".lean")).read_text().splitlines()
        targets = [{"name": full, "line": audit_lines.index("#print axioms " + full) + 1, "column": 0}
                   for full in NAMES[name]]
        axioms = axiom_reports(messages, audit_name + ".lean", targets)
        out, err = command(name + "-kernel", ["leanchecker", "-v", name], 600, env)
        need(err.read_bytes() == b"", "kernel stderr: " + name)
        need("replaying " + name in out.read_text().splitlines(), "kernel replay marker: " + name)
        objects = []
        for path in sorted(STAGE.glob(name + ".olean*")):
            shutil.copyfile(path, RESULT / path.name)
            objects.append({"path": path.name, "bytes": path.stat().st_size, "sha256": sha(path)})
        need(any(p["path"] == name + ".olean" for p in objects), "missing object")
        results.append({"module": name, "status": "ACCEPTED_RESEARCH", "source_sha256": row["candidate_sha256"],
                        "objects": objects, "axioms": axioms, "original_compile_axioms": compile_axioms, "warnings": 0,
                        "strict_warning_check": True, "synchronous_elaboration": True, "independent_kernel": True})
        write("module-results.json", {"status": "IN_PROGRESS", "modules": results, "stock_verdict": None, "registered_H2_proved": False})
    write("module-results.json", {"session_id": "sess-20261211-2239-0366", "status": "ACCEPTED_RESEARCH",
          "modules": results, "source_authentication_sha256": sha(RESULT / "source-authentication.json"),
          "runtime_pins_sha256": sha(RESULT / "runtime-pins.json"), "stock_verdict": None,
          "registered_H2_proved": False, "root_proved": False, "scope": "finite rational normalization and shell band identities only"})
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
        need(mode in {"source", "setup", "check", "manifest"}, "usage: check.py source|setup|check|manifest")
        {"source": source, "setup": setup, "check": check, "manifest": artifact_manifest}[mode]()
    except Exception as error:
        if RESULT.exists():
            write("failure.json", {"mode": mode, "exception": type(error).__name__, "message": str(error)})
        raise
    finally:
        artifact_manifest()
