#!/usr/bin/env python3
"""Authenticate a pinned successful hosted rational-shell result without Lean.

This verifier reads the original artifact ZIP and raw GitHub run/jobs/artifacts
responses. It hashes every actual archive member and native object, checks all
recorded setup/proof commands and reports, and writes only its own review JSON
after every gate succeeds. It never executes a compiler or a kernel checker.
"""

import argparse
import hashlib
import io
import json
import math
import re
import stat
import subprocess
import zipfile
from pathlib import Path, PurePosixPath

SESSION = "sess-20261211-2239-0366"
# Bind these only after the repaired source and successful artifact are observed.
SOURCE_COMMIT = "8c07409cde5740e4b3b0dea7816060df142daf25"
RUN_ID = 48902343812
JOB_ID = 150396338405
ARTIFACT_ID = 16583348434
ARTIFACT_BYTES = 285549
ARTIFACT_SHA256 = "91377daf3e7b41ad3c984771346812579babe5b6b19d8ce2248f6028662f798e"
BINDINGS_SHA256 = "60ee42d253b1ef62da3559b03462304be28cdf61f07ba4757f9120853e584a38"
RUN_ATTEMPT = 1

BASE = "b88a43d7221b16a418e3092a1d6753304579b126"
ORIGINAL_CANDIDATE_COMMIT = "c5b4b9a336ff17e5bf7a88c4f6a9fb9b24c4e2c9"
ORIGINAL_CANDIDATE_SHA256 = "bd0fcea25e535b515bf914a157d3f9cf29fce15fde6162134c478e19c8440683"
DEPENDENCY_BLOB = "29e85b3b5d037d3148192426fa0a17759300ebae"
REPOSITORY_ID = 1481102258
BRANCH = "swarm/problem-Erdos1191.erdos_1191.parts.i"
WORKFLOW_ID = 450514199
WORKFLOW_NAME = "Verify finite Erdős 1191 rational dyadic shell identities"
WORKFLOW_PATH = ".github/workflows/e1191-dyadic-rational-0366.yml"
WORKFLOW_SHA256 = "49a03def93acba41f298605d335efc7c6939f57c315423f4cb435a3424edcc4a"
REL = "verification/erdos1191/regularity/session-0366/dyadic-rational/"
DRIVER_SHA256 = "52613d70e290677d011068c1c4c37a6e67cb9b59baee39e9e71ae80f55f54ffc"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
LEAN_ARCHIVE_SHA256 = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
LEAN_ARCHIVE_BYTES = 570405234
FC_MANIFEST_SHA256 = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
EXECUTABLE_SHA256 = {
    "lean": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
    "leanchecker": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0",
    "lake": "60330ab6f07dce20f3fa9ebb08e8b984ea9549eac172afeb15d9d2227060e2b3",
}
# This order is the actual Lake import-path order; dictionary equality also checks all revisions.
PACKAGES = {
    "Cli": "6130a47896ce867c6a4a55373441e59e565bad0f",
    "batteries": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
    "Qq": "92c15be17b7caf78c2ad767ec40f89052d908d81",
    "aesop": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
    "proofwidgets": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
    "importGraph": "16f02aa7642864af59f1ff0e384a015994db9118",
    "LeanSearchClient": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
    "plausible": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
}
WORK = "/home/runner/work/math-work/math-work"
RUNTIME = "/home/runner/work/_temp/e1191-dyadic-rational-0366-runtime"
RUNTIME_ARCHIVE = RUNTIME + "/lean-4.33.1-linux.tar.zst"
RUNTIME_ROOT = RUNTIME + "/lean-4.33.1-linux"
SOURCES = {
    "DyadicShellIdentity7759": {
        "path": "lemmas/DyadicShellIdentity7759.lean", "bytes": 8904,
        "sha256": "f2dfae58cdc9171bd3ae6766e64e5438c44caf5098cfe68f3ebe394d685499a3",
        "origin": "immutable_dependency",
    },
    "DyadicRationalShell0366": {
        "path": "lemmas/DyadicRationalShell0366.lean", "bytes": 5130,
        "sha256": "17f8e30ae82c25e4e2068747880a96d23cbfb555672af0d0a9019757b74ed4e5",
        "origin": "new_component",
    },
    "ExpectedTypes": {
        "path": REL + "ExpectedTypes.lean", "bytes": 1956,
        "sha256": "9e0d86b06767a9c6dd86db889ea7596ca106c63a48b4d63cca0afa5bf250c177",
        "origin": "independent_contracts",
    },
}
DEPENDENCY_NAMES = [
    "sumThrough", "sumThrough_zero", "sumThrough_succ", "sumThrough_congr", "sumThrough_mul",
    "weightedPrefix", "weightedPrefix_zero", "weightedPrefix_succ", "weightedPrefix_split",
    "cumulative", "increment", "shell", "cumulative_eq_weightedPrefix", "cumulative_eq_sum",
    "shell_eq_cumulative_increments", "shell_eq_weightedPrefix", "shell_eq_increment_sum",
    "shell_eq_difference_sum", "shell_identity_of_steps", "shell_identity", "endpoint_le_cumulative",
    "shell_le_cumulative", "cumulative_le_twice_shell", "two_sided", "cumulative_step_le",
    "shell_step_le", "zero_profile", "shell_eq_zero_iff",
]
NEW_NAMES = ["cumulative_rat_eq_sum", "shell_rat_eq_difference_sum", "shell_rat_identity", "shell_rat_band_difference"]
NAMES = {
    "DyadicShellIdentity7759": ["DyadicShellIdentity7759." + n for n in DEPENDENCY_NAMES],
    "DyadicRationalShell0366": ["DyadicRationalShell0366." + n for n in NEW_NAMES],
    "ExpectedTypes": ["DyadicRationalShell0366Expected." + n for n in NEW_NAMES],
}
ORIGINAL_NAMES = [
    "sumThrough_zero", "sumThrough_succ", "sumThrough_congr", "sumThrough_mul",
    "weightedPrefix_zero", "weightedPrefix_succ", "weightedPrefix_split", "cumulative_eq_weightedPrefix",
    "shell_eq_cumulative_increments", "shell_eq_weightedPrefix", "cumulative_eq_sum",
    "shell_eq_increment_sum", "shell_eq_difference_sum", "shell_identity_of_steps", "shell_identity",
    "endpoint_le_cumulative", "shell_le_cumulative", "cumulative_le_twice_shell", "two_sided",
    "cumulative_step_le", "shell_step_le", "zero_profile", "shell_eq_zero_iff",
]
ORIGINAL_PRINTS = [{"name": "DyadicShellIdentity7759." + n, "line": 201 + i, "column": 0}
                   for i, n in enumerate(ORIGINAL_NAMES)]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SETUP = {
    "runtime-download": (["curl", "--fail", "--location", "--retry", "3", "--output", RUNTIME_ARCHIVE,
                          "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"], 1200, WORK),
    "runtime-extract": (["tar", "--zstd", "-xf", RUNTIME_ARCHIVE, "-C", RUNTIME], 300, WORK),
    "runtime-version": (["lean", "--version"], 60, WORK),
    "mathlib-cache": (["lake", "exe", "cache", "get"], 2400, WORK + "/formal"),
}


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "duplicate JSON key: " + key)
        result[key] = value
    return result


def bad_constant(value):
    raise RuntimeError("invalid JSON constant: " + value)


def read_json(data):
    return json.loads(data, object_pairs_hook=unique_object, parse_constant=bad_constant)


def declarations(data, include_private=False):
    pattern = r"(?m)^(?:private\s+)?theorem\s+([A-Za-z0-9_]+)\b[\s\S]*?:=" if include_private else r"(?m)^theorem\s+([A-Za-z0-9_]+)\b[\s\S]*?:="
    return {m.group(1): " ".join(m.group(0).split()) for m in re.finditer(pattern, data.decode())}


def named_reports(data, filename, expected, recorded):
    messages = [read_json(line) for line in data.splitlines() if line.strip()]
    need(len(messages) == len(expected) == len(recorded), "exact axiom report count: " + filename)
    need([row["name"] for row in recorded] == [row["name"] for row in expected], "recorded axiom inventory")
    checked = []
    for target, record in zip(expected, recorded):
        full = target["name"]
        matches = [m for m in messages if m.get("severity") == "information" and
                   Path(m.get("fileName", "")).name == filename and
                   m.get("pos") == {"line": target["line"], "column": target["column"]} and
                   m.get("data", "").startswith("'" + full + "' ")]
        need(len(matches) == 1, "unique report/name/position: " + full)
        report = " ".join(matches[0]["data"].split())
        match = re.fullmatch("'" + re.escape(full) + r"' depends on axioms: \[([^\]]*)\]", report)
        no_axioms = report == "'" + full + "' does not depend on any axioms"
        need(no_axioms or match is not None, "axiom report syntax")
        used = [] if no_axioms else [part.strip() for part in match[1].split(",") if part.strip()]
        need(set(used) <= ALLOWED_AXIOMS and record == {**target, "axioms": used, "report": report},
             "permitted actual axiom report: " + full)
        checked.append({**target, "file": filename, "axioms": used})
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--packet", required=True, type=Path,
                        help="contains artifact.zip, run.json, jobs.json and artifacts.json")
    args = parser.parse_args()
    need(all(value is not None for value in [SOURCE_COMMIT, RUN_ID, JOB_ID, ARTIFACT_ID, ARTIFACT_BYTES,
                                             ARTIFACT_SHA256, BINDINGS_SHA256]), "successful-run pins are still pending")
    repo, packet = args.repo.resolve(), args.packet.resolve()
    metadata_bytes = {name: (packet / name).read_bytes() for name in ["run.json", "jobs.json", "artifacts.json"]}
    run, jobs, artifacts = [read_json(metadata_bytes[name]) for name in ["run.json", "jobs.json", "artifacts.json"]]
    need(run["id"] == RUN_ID and run["run_attempt"] == RUN_ATTEMPT and run["head_sha"] == SOURCE_COMMIT and
         run["head_branch"] == BRANCH, "run source identity")
    need(run["workflow_id"] == WORKFLOW_ID and run["path"] == WORKFLOW_PATH and run["name"] == WORKFLOW_NAME and
         run["event"] == "push", "workflow identity")
    need(run["repository"]["id"] == REPOSITORY_ID and run["repository"]["full_name"] == "tharunekam/math-work" and
         run["head_repository"]["id"] == REPOSITORY_ID, "repository identity")
    need(run["status"] == "completed" and run["conclusion"] == "success", "successful run required")
    need(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "complete job inventory")
    job = jobs["jobs"][0]
    need(job["id"] == JOB_ID and job["run_id"] == RUN_ID and job["run_attempt"] == RUN_ATTEMPT and
         job["head_sha"] == SOURCE_COMMIT and job["head_branch"] == BRANCH, "job source identity")
    need(job["name"] == "rational-shell" and job["workflow_name"] == WORKFLOW_NAME and
         job["status"] == "completed" and job["conclusion"] == "success", "successful expected job")
    need(bool(job["steps"]) and all(s["status"] == "completed" and s["conclusion"] == "success"
                                   for s in job["steps"]), "successful job steps")
    need(artifacts["total_count"] == 1 and len(artifacts["artifacts"]) == 1, "artifact inventory")
    artifact = artifacts["artifacts"][0]
    need(artifact["id"] == ARTIFACT_ID and artifact["name"] == f"e1191-dyadic-rational-0366-{RUN_ID}-{RUN_ATTEMPT}" and
         artifact["size_in_bytes"] == ARTIFACT_BYTES and artifact["digest"] == "sha256:" + ARTIFACT_SHA256,
         "observed artifact identity/digest")
    origin = artifact["workflow_run"]
    need(origin["id"] == RUN_ID and origin["head_sha"] == SOURCE_COMMIT and origin["head_branch"] == BRANCH and
         origin["repository_id"] == REPOSITORY_ID and origin["head_repository_id"] == REPOSITORY_ID,
         "artifact run binding")
    zip_bytes = (packet / "artifact.zip").read_bytes()
    need(len(zip_bytes) == ARTIFACT_BYTES and sha(zip_bytes) == ARTIFACT_SHA256, "actual original ZIP bytes")

    command_names = [*SETUP, *(module + "-" + kind for module in SOURCES for kind in ["compile", "axioms", "kernel"])]
    native_names = {module + ".olean" for module in SOURCES}
    expected_members = {
        "artifact-manifest.json", "check.py", "commands.json", "source-authentication.json", "source-bindings.json",
        "runtime-pins.json", "module-results.json", "runtime-archive.json", "runtime-executables.json",
        "lake-manifest.json", "lean-toolchain", *native_names,
        *(module + ".lean" for module in SOURCES), *("Audit_" + module + ".lean" for module in SOURCES),
        *(name + "." + ext for name in command_names for ext in ["stdout", "stderr", "resources"]),
    }
    with zipfile.ZipFile(io.BytesIO(zip_bytes)) as archive:
        names = archive.namelist()
        need(len(names) == len(set(names)) == 59 and set(names) == expected_members, "complete successful archive inventory")
        for info in archive.infolist():
            name = info.filename
            need(PurePosixPath(name).name == name and not name.startswith(".") and "\\" not in name and
                 not info.is_dir() and not (info.flag_bits & 1), "safe flat archive member")
            need(stat.S_IFMT(info.external_attr >> 16) in {0, stat.S_IFREG}, "regular non-link archive member")
        need(archive.testzip() is None, "all ZIP CRCs")
        files = {name: archive.read(name) for name in names}
    entries = read_json(files["artifact-manifest.json"])["files"]
    need(len(entries) == 58 and len({e["path"] for e in entries}) == 58 and
         {e["path"] for e in entries} == expected_members - {"artifact-manifest.json"}, "full manifest coverage")
    for entry in entries:
        data = files[entry["path"]]
        need(len(data) == entry["bytes"] and sha(data) == entry["sha256"], "actual member hash: " + entry["path"])

    def git_bytes(commit, path):
        return subprocess.check_output(["git", "-C", str(repo), "show", commit + ":" + path])

    need(sha(git_bytes(SOURCE_COMMIT, WORKFLOW_PATH)) == WORKFLOW_SHA256, "reviewed workflow bytes")
    for name, expected_hash in [("check.py", DRIVER_SHA256), ("source-bindings.json", BINDINGS_SHA256)]:
        need(files[name] == git_bytes(SOURCE_COMMIT, REL + name) and sha(files[name]) == expected_hash,
             "exact committed harness: " + name)
    manifest, binding = [read_json(files[name]) for name in ["source-bindings.json", "source-authentication.json"]]
    need(manifest["baseline_commit"] == binding["baseline_commit"] == BASE and binding["harness_commit"] == SOURCE_COMMIT,
         "source commits")
    need(manifest["session_id"] == binding["session_id"] == SESSION and manifest["audit_names"] == binding["audit_names"] == NAMES,
         "source session/public inventory")
    need(manifest["original_prints"] == binding["original_prints"] == ORIGINAL_PRINTS, "all original print positions")
    need(binding["driver_sha256"] == DRIVER_SHA256 and binding["manifest_sha256"] == BINDINGS_SHA256, "source binding hashes")
    need(binding["canonical_snapshot"] == manifest["canonical_snapshot"] and
         manifest["canonical_snapshot"]["canonical_lookup_in_this_workflow"] is False and
         manifest["canonical_snapshot"]["registered_stock_checker_run"] is False, "historical canonical-metadata boundary")
    for record in [manifest, binding]:
        need(record["registered_H2_proved"] is False and record["stock_verdict"] is None, "finite-support scope")
    need(manifest["root_proved"] is False and manifest["package_revisions"] == PACKAGES and
         manifest["executable_sha256"] == EXECUTABLE_SHA256, "manifest scope/runtime pins")
    need([s["module"] for s in manifest["sources"]] == list(SOURCES) and
         [s["module"] for s in binding["sources"]] == list(SOURCES), "source inventory/order")
    for row, bound in zip(manifest["sources"], binding["sources"]):
        name, expected = row["module"], SOURCES[row["module"]]
        source = files[name + ".lean"]
        need(source == git_bytes(SOURCE_COMMIT, expected["path"]) and len(source) == expected["bytes"] and
             sha(source) == expected["sha256"], "reviewed exact source: " + name)
        need(row["candidate_path"] == expected["path"] and row["candidate_sha256"] == expected["sha256"] and
             row["candidate_bytes"] == expected["bytes"] and row["origin"] == expected["origin"], "manifest source row")
        need(all(bound[key] == value for key, value in row.items()) and bound["public_names"] == NAMES[name],
             "complete source-row binding")
        original_prints = ORIGINAL_PRINTS if name == "DyadicShellIdentity7759" else []
        need(bound["original_prints"] == original_prints, "compile print inventory")
        actual_prints = [{"name": line.removeprefix("#print axioms "), "line": i, "column": 0}
                         for i, line in enumerate(source.decode().splitlines(), 1) if line.startswith("#print axioms ")]
        need(actual_prints == original_prints, "actual source print positions")
        need(not re.search(rb"\b(?:sorry|admit|axiom)\b", source) and
             not re.search(rb"^\s*(?:unsafe|opaque)\b", source, re.M), "source placeholder/custom axiom")
        generated = ("import " + name + "\n\n" + "\n".join("#print axioms " + n for n in NAMES[name]) + "\n").encode()
        need(files["Audit_" + name + ".lean"] == generated and bound["audit_source_sha256"] == sha(generated),
             "regenerated audit source: " + name)
        if name == "DyadicShellIdentity7759":
            original = git_bytes(BASE, expected["path"])
            blob = hashlib.sha1(b"blob " + str(len(original)).encode() + b"\0" + original).hexdigest()
            need(source == original and blob == DEPENDENCY_BLOB and row["original_commit"] == BASE and
                 row["original_blob"] == DEPENDENCY_BLOB and row["original_sha256"] == expected["sha256"] and
                 row["original_path"] == expected["path"], "immutable original dependency")
    original = git_bytes(ORIGINAL_CANDIDATE_COMMIT, SOURCES["DyadicRationalShell0366"]["path"])
    need(sha(original) == ORIGINAL_CANDIDATE_SHA256 and original.count(b"field_simp [hpow, htwo] <;> ring") == 2,
         "reviewed original candidate")
    repaired = files["DyadicRationalShell0366.lean"]
    need(original.replace(b"field_simp [hpow, htwo] <;> ring", b"field_simp [hpow, htwo]") == repaired,
         "exact two unreachable-tactic deletions")
    need(declarations(original, True) == declarations(repaired, True) and
         list(declarations(repaired)) == NEW_NAMES and declarations(repaired) == declarations(files["ExpectedTypes.lean"]),
         "unchanged hypotheses and exact independent contracts")

    runtime = read_json(files["runtime-pins.json"])
    need(runtime["formal_conjectures"] == FC and runtime["mathlib"] == PACKAGES["mathlib"] and
         runtime["packages"] == PACKAGES, "pinned environment and all nine packages")
    version = f"Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit {LEAN}, Release)"
    need(runtime["lean_version"] == version and files["runtime-version.stdout"].decode().strip() == version and
         files["runtime-version.stderr"] == b"", "actual compiler version")
    need(runtime["executable_sha256"] == EXECUTABLE_SHA256, "compiler/checker/Lake pins")
    executables = read_json(files["runtime-executables.json"])
    need(runtime["executables"] == executables and set(executables) == set(EXECUTABLE_SHA256), "consistent executable receipts")
    for name, expected in EXECUTABLE_SHA256.items():
        need(executables[name]["path"] == RUNTIME_ROOT + "/bin/" + name and executables[name]["sha256"] == expected and
             isinstance(executables[name]["bytes"], int) and executables[name]["bytes"] > 0, "hosted executable hash: " + name)
    archive_receipt = read_json(files["runtime-archive.json"])
    need(archive_receipt == {"bytes": LEAN_ARCHIVE_BYTES, "sha256": LEAN_ARCHIVE_SHA256}, "hosted release archive authentication")
    need(sha(files["lake-manifest.json"]) == FC_MANIFEST_SHA256 and runtime["lake_manifest_sha256"] == FC_MANIFEST_SHA256,
         "actual pinned Lake manifest bytes")
    packages = read_json(files["lake-manifest.json"])["packages"]
    need(len(packages) == 9 and {p["name"]: p["rev"] for p in packages} == PACKAGES, "manifest package revisions")
    need(files["lean-toolchain"] == b"leanprover/lean4:v4.33.1\n", "pinned FC toolchain file")

    commands = read_json(files["commands.json"])
    need([c["name"] for c in commands] == command_names, "all thirteen setup/proof commands")
    import_path = [WORK + "/formal/.lake/packages/" + p + "/.lake/build/lib/lean" for p in PACKAGES]
    import_path += [WORK + "/formal/.lake/build/lib/lean", RUNTIME_ROOT + "/lib/lean", WORK + "/stage"]
    command_summary = []
    for command in commands:
        name = command["name"]
        if name in SETUP:
            argv, timeout, cwd = SETUP[name]
            need(command["LEAN_PATH"] is None, "bootstrap import environment")
        else:
            module, kind = name.rsplit("-", 1)
            if kind == "compile":
                argv = ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json", "-o", module + ".olean", module + ".lean"]
            elif kind == "axioms":
                argv = ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json", "Audit_" + module + ".lean"]
            else:
                argv = ["leanchecker", "-v", module]
            timeout, cwd = (300 if kind == "axioms" else 600), WORK + "/stage"
            need(command["LEAN_PATH"].split(":") == import_path, "exact proof import environment")
            need(files[name + ".stderr"] == b"", "empty proof stderr: " + name)
            if kind == "kernel":
                need(files[name + ".stdout"].decode().splitlines().count("replaying " + module) == 1, "kernel replay marker")
            else:
                messages = [read_json(line) for line in files[name + ".stdout"].splitlines() if line.strip()]
                need(all(m.get("severity") == "information" for m in messages), "zero warnings/errors: " + name)
        executed = ["/usr/bin/time", "-v", "-o", WORK + "/result/" + name + ".resources",
                    "timeout", "--kill-after=30s", str(timeout) + "s", *argv]
        need(command["argv"] == argv and command["executed_argv"] == executed and command["cwd"] == cwd and
             command["timeout_seconds"] == timeout, "actual exact command: " + name)
        need(command["exit_code"] == 0 and math.isfinite(command["seconds"]) and command["seconds"] > 0 and
             re.fullmatch(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z", command["started_utc"]) is not None,
             "successful measured command: " + name)
        for extension in ["stdout", "stderr", "resources"]:
            need(sha(files[name + "." + extension]) == command[extension + "_sha256"], "actual command stream hash")
        resources = files[name + ".resources"].decode().splitlines()
        need(resources.count('\tCommand being timed: "' + " ".join(executed[4:]) + '"') == 1 and
             resources.count("\tExit status: 0") == 1 and len([line for line in resources if "Exit status:" in line]) == 1,
             "resource command/exit receipt")
        rss = [re.fullmatch(r"\s*Maximum resident set size \(kbytes\): (\d+)", line) for line in resources]
        rss = [int(m[1]) for m in rss if m]
        need(len(rss) == 1 and rss[0] > 0, "actual memory measurement")
        command_summary.append({**command, "maximum_resident_set_KiB": rss[0]})

    result = read_json(files["module-results.json"])
    need(result["session_id"] == SESSION and result["status"] == "ACCEPTED_RESEARCH" and
         [m["module"] for m in result["modules"]] == list(SOURCES), "complete successful result")
    need(result["registered_H2_proved"] is False and result["root_proved"] is False and result["stock_verdict"] is None and
         result["scope"] == "finite rational normalization and shell band identities only", "exact result boundary")
    need(result["source_authentication_sha256"] == sha(files["source-authentication.json"]) and
         result["runtime_pins_sha256"] == sha(files["runtime-pins.json"]), "complete source/runtime binding")
    generated_reports, original_reports, objects = [], [], []
    for module in result["modules"]:
        name = module["module"]
        need(module["status"] == "ACCEPTED_RESEARCH" and module["source_sha256"] == SOURCES[name]["sha256"] and
             module["warnings"] == 0 and all(module[k] is True for k in ["strict_warning_check", "synchronous_elaboration", "independent_kernel"]),
             "strict accepted module gates")
        original_targets = ORIGINAL_PRINTS if name == "DyadicShellIdentity7759" else []
        original_reports += named_reports(files[name + "-compile.stdout"], name + ".lean", original_targets,
                                          module["original_compile_axioms"])
        targets = [{"name": full, "line": i + 3, "column": 0} for i, full in enumerate(NAMES[name])]
        generated_reports += named_reports(files[name + "-axioms.stdout"], "Audit_" + name + ".lean", targets, module["axioms"])
        need(len(module["objects"]) == 1 and module["objects"][0]["path"] == name + ".olean", "exact native object inventory")
        obj = module["objects"][0]
        need(len(files[obj["path"]]) == obj["bytes"] and sha(files[obj["path"]]) == obj["sha256"], "actual native object bytes")
        objects.append(obj)
    need(len(generated_reports) == 36 and len(original_reports) == 23 and len(objects) == 3, "complete report/object totals")

    review = {
        "session_id": SESSION, "reviewer": "/root/audit_swarm", "status": "AUTHENTICATED_FINITE_RATIONAL_SUPPORT",
        "source_commit": SOURCE_COMMIT, "baseline_commit": BASE, "sources": SOURCES,
        "run_id": RUN_ID, "job_id": JOB_ID, "run_attempt": RUN_ATTEMPT, "artifact_id": ARTIFACT_ID,
        "artifact_bytes": len(zip_bytes), "artifact_sha256": sha(zip_bytes), "ZIP_members_checked": len(files),
        "manifest_entries_checked": len(entries), "all_CRCs_and_actual_member_hashes_checked": True,
        "authenticator_sha256": sha(Path(__file__).read_bytes()), "driver_sha256": DRIVER_SHA256,
        "workflow_sha256": WORKFLOW_SHA256, "source_bindings_sha256": BINDINGS_SHA256,
        "raw_metadata_sha256": {name: sha(data) for name, data in metadata_bytes.items()},
        "new_theorems": NAMES["DyadicRationalShell0366"], "exact_four_contracts_checked": True,
        "exact_two_unreachable_tactic_deletions_checked": True,
        "generated_public_axiom_reports_checked": len(generated_reports), "original_compile_axiom_reports_checked": len(original_reports),
        "generated_reports": generated_reports, "original_reports": original_reports,
        "recorded_hosted_runtime_pins": runtime, "recorded_hosted_release_archive": archive_receipt,
        "commands_checked": len(commands), "strict_compile_commands": 3, "independent_kernel_replays": 3,
        "commands": command_summary, "native_objects_hashed_from_original_ZIP": objects,
        "member_hashes": [{"path": name, "bytes": len(files[name]), "sha256": sha(files[name]),
                           "kind": "native_object" if name in native_names else "text"} for name in sorted(files)],
        "local_Lean_execution": False, "native_objects_extracted": False, "registered_H2_proved": False,
        "root_proved": False, "stock_verdict": None, "actual_endpoint_transport_proved": False,
        "scope": "Finite rational normalization and shell-band identities only.",
        "boundary": "Offline authentication of recorded hosted verification, not a new Lean run, analytic isolation result, actual endpoint transport, registered H2/root proof, or stock-checker acceptance.",
    }
    output = packet / "independent-verification-review.json"
    need(not output.is_symlink(), "review output is not a link")
    output.write_text(json.dumps(review, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: review[k] for k in ["status", "source_commit", "run_id", "job_id", "artifact_id", "artifact_sha256",
                                           "ZIP_members_checked", "commands_checked", "generated_public_axiom_reports_checked",
                                           "original_compile_axiom_reports_checked", "independent_kernel_replays",
                                           "registered_H2_proved", "stock_verdict", "local_Lean_execution"]}, indent=2))


if __name__ == "__main__":
    need(__debug__, "optimized Python is not supported")
    main()
