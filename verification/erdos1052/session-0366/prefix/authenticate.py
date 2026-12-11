#!/usr/bin/env python3
"""Authenticate the recorded conditional-prefix run without executing Lean.

Inputs are the exact downloaded result.zip and raw artifact.json, run.json and
job.json in hosted-48893127142/. The immutable source commits must be available
in the local math-work Git repository. Binary objects are streamed and hashed;
only textual artifact members are copied to raw/. This is evidence of the
recorded hosted run, never a new kernel replay or an upstream stock verdict.
"""

import argparse
import ast
import datetime
import difflib
import hashlib
import io
import json
import math
import re
import stat
import subprocess
import tarfile
import zipfile
from pathlib import Path, PurePosixPath

RUN = 48893127142
JOB = 150364609183
ATTEMPT = 1
REPOSITORY = "tharunekam/math-work"
REPOSITORY_ID = 1481102258
BRANCH = "swarm/problem-Erdos1052.erdos_1052"
HEAD = "6dc85bc1ee8d673b1592029756474d4c101a5230"
ARCHIVE = "72810b73c2152aac1614a7cb6000d8fb03b856b8"
REL = "verification/erdos1052/session-0366/prefix"
OLD = "verification/erdos1052/session-da78/h3-prefix"
WORKFLOW = ".github/workflows/erdos1052-prefix-0366.yml"
WORKFLOW_NAME = "Check the warning-repaired conditional H3 prefix"
TARGET = "H3Prefix0366"
MODULE = "OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1"
ORIGINAL_SHA = "119cbb488a5b96036990c672f413a67c45573a058fbda9e5c357f11b5f1edd14"
CANDIDATE_SHA = "7a964dc11f6f285a0a4060c638e2a57cf38cb782f1679dd48db62beef9d12613"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
SETUP_SHA = "7743e3333508056373c8ac9806647acdbb7fc2b9bd95ea9a31d64ee00bd1d5c0"
NAMES = ["WitegRegisteredStart.initial_state", "WitegRegisteredBalance.from_registered",
         "WitegRegisteredLive.initial", "WitegNumericInstructions.finish",
         "WitegRejectedCover.registered_of_rows"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
STAGES = {
    "warm": (["lake", "build", MODULE], 1800),
    "no-build": (["lake", "--no-build", "--no-cache", "build", MODULE], 300),
    "compile": (["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json",
                 "-o", TARGET + ".olean", TARGET + ".lean"], 1200),
    "kernel": (["leanchecker", "-v", TARGET], 1200),
}


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def stream_hash(stream, limit=None):
    digest = hashlib.sha256()
    size = 0
    while block := stream.read(1024 * 1024):
        size += len(block)
        need(limit is None or size <= limit, "member exceeds declared size")
        digest.update(block)
    return {"bytes": size, "sha256": digest.hexdigest()}


def safe_name(name, directory=False):
    need(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
         "invalid archive name")
    stripped = name[:-1] if directory and name.endswith("/") else name
    pieces = stripped.split("/")
    need(not PurePosixPath(stripped).is_absolute() and
         all(piece not in {"", ".", ".."} for piece in pieces) and
         not re.match(r"^[A-Za-z]:", stripped), "unsafe archive name: " + name)
    return stripped


def date(value):
    return datetime.datetime.fromisoformat(value.replace("Z", "+00:00"))


def read_git(repo, revision, path):
    proc = subprocess.run(["git", "-C", str(repo), "show", revision + ":" + path],
                          capture_output=True)
    need(proc.returncode == 0, "missing immutable Git input: " + revision + ":" + path)
    return proc.stdout


def literal_assignment(source, variable):
    """Read a pinned literal; do not execute the old authenticator as code."""
    for node in ast.parse(source.decode()).body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == variable
                                               for t in node.targets):
            return ast.literal_eval(node.value)
    raise ValueError("missing pinned literal: " + variable)


def archived_setup(repo):
    get = lambda path: read_git(repo, ARCHIVE, OLD + "/" + path)
    parts = json.loads(get("setup/parts.json"))
    need([row["index"] for row in parts] == list(range(17)), "setup part order")
    joined = io.BytesIO()
    for row in parts:
        name = PurePosixPath(row["path"]).name
        safe_name(name)
        data = get("setup/" + name)
        need(len(data) == row["size"] and sha(data) == row["sha256"] and
             git_blob(data) == row["blob"], "setup part bytes: " + name)
        joined.write(data)
    need(joined.tell() == 16890377 and sha(joined.getbuffer()) == SETUP_SHA, "setup ZIP identity")
    joined.seek(0)
    receipt = json.loads(get("setup/receipt.json"))
    with zipfile.ZipFile(joined) as archive:
        need(sorted(archive.namelist()) == ["SHA256SUMS", "setup-manifest.json", "setup-payload.tar"],
             "setup ZIP inventory")
        manifest_bytes = archive.read("setup-manifest.json")
        need(sha(manifest_bytes) == receipt["manifest_sha256"], "setup manifest identity")
        manifest = json.loads(manifest_bytes)
        with archive.open("setup-payload.tar") as stream:
            observed = stream_hash(stream)
        need(observed["sha256"] == receipt["tar_sha256"], "setup TAR identity")
        # Reading every member to its end also checks every original ZIP CRC.
        archive.read("SHA256SUMS")
    pins = literal_assignment(get("setup-audit.py"), "pins")
    return receipt, manifest["payload_files"], pins


def authenticate(repo, packet):
    metadata_bytes = {name: (packet / (name + ".json")).read_bytes()
                      for name in ["artifact", "run", "job"]}
    artifact, run, job = [json.loads(metadata_bytes[name]) for name in ["artifact", "run", "job"]]
    need(run["id"] == RUN and run["run_attempt"] == ATTEMPT and run["head_sha"] == HEAD,
         "run ID/attempt/head")
    need(run["status"] == "completed" and run["conclusion"] == "success", "run not successful")
    need(run["repository"]["full_name"] == REPOSITORY and run["repository"]["id"] == REPOSITORY_ID,
         "run repository")
    need(run["head_repository"]["full_name"] == REPOSITORY and run["event"] == "push" and
         run["head_branch"] == BRANCH, "run event or branch")
    need(run["path"] == WORKFLOW and run["name"] == WORKFLOW_NAME, "workflow path/name")
    need(run["html_url"] == f"https://github.com/{REPOSITORY}/actions/runs/{RUN}", "run URL")
    need(job["id"] == JOB and job["run_id"] == RUN and job["run_attempt"] == ATTEMPT and
         job["head_sha"] == HEAD and job["name"] == "prefix", "job identity")
    need(job["status"] == "completed" and job["conclusion"] == "success", "job not successful")
    need(job["html_url"] == f"https://github.com/{REPOSITORY}/actions/runs/{RUN}/job/{JOB}", "job URL")
    need(date(job["started_at"]) <= date(job["completed_at"]), "job timestamps")
    required_steps = [
        "Verify the exact candidate and minimal patch before compilation",
        "Install and verify the exact compiler", "Restore the pinned Mathlib cache",
        "Authenticate and restore the nine canonical native dependencies",
        "Build the complete actual import closure and verify no-build",
        "Compile synchronously with warnings fatal and replay the independent kernel",
        "Retain all raw logs, command receipts and native objects",
    ]
    for name in required_steps:
        matching = [step for step in job["steps"] if step["name"] == name]
        need(len(matching) == 1 and matching[0]["status"] == "completed" and
             matching[0]["conclusion"] == "success", "required step: " + name)
    need(artifact["name"] == f"h3-prefix-0366-result-{RUN}-{ATTEMPT}" and
         artifact["expired"] is False and isinstance(artifact["id"], int), "artifact name/state")
    arun = artifact["workflow_run"]
    need(arun["id"] == RUN and arun["head_sha"] == HEAD and arun["head_branch"] == BRANCH and
         arun["repository_id"] == arun["head_repository_id"] == REPOSITORY_ID, "artifact run identity")
    need(artifact["url"] == f"https://api.github.com/repos/{REPOSITORY}/actions/artifacts/{artifact['id']}",
         "artifact URL")
    with (packet / "result.zip").open("rb") as stream:
        zip_identity = stream_hash(stream)
    need(zip_identity["bytes"] == artifact["size_in_bytes"] and
         "sha256:" + zip_identity["sha256"] == artifact["digest"], "downloaded artifact digest/size")

    pinned_paths = ["lemmas/H3Prefix0366.lean", REL + "/repair_prefix.py", REL + "/repair.json",
                    REL + "/check.py", WORKFLOW]
    pinned = {path: read_git(repo, HEAD, path) for path in pinned_paths}
    candidate = pinned["lemmas/H3Prefix0366.lean"]
    need(sha(candidate) == CANDIDATE_SHA and len(candidate) == 497795, "pinned candidate identity")
    original = read_git(repo, ARCHIVE, OLD + "/raw-result/H3Bridge.lean")
    need(sha(original) == ORIGINAL_SHA, "archived conditional source")
    expected_setup, expected_payload, expected_pins = archived_setup(repo)
    need(expected_pins["lean_commit"] == LEAN_COMMIT and
         expected_pins["formal_commit"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53" and
         expected_pins["packages"]["mathlib"] == "0df444a360eaa60ab8c11dca51a86af692955474",
         "pinned compiler/dependencies")

    members = {}
    texts = {}
    native_tar_members = {}
    with zipfile.ZipFile(packet / "result.zip") as archive:
        names = set()
        for info in archive.infolist():
            name = safe_name(info.filename, info.is_dir())
            need(name not in names, "duplicate ZIP member: " + name)
            names.add(name)
            mode = info.external_attr >> 16
            need(not stat.S_ISLNK(mode) and (not stat.S_IFMT(mode) or
                 stat.S_ISDIR(mode) or stat.S_ISREG(mode)), "nonregular ZIP entry: " + name)
            need(not (info.flag_bits & 1), "encrypted ZIP member")
            if info.is_dir():
                continue
            # The reviewed uploader places the files directly at the artifact root.
            need("/" not in name, "unexpected nested result member: " + name)
            with archive.open(info) as stream:
                observed = stream_hash(stream, info.file_size)
            need(observed["bytes"] == info.file_size, "ZIP member length: " + name)
            members[name] = {**observed, "crc32": f"{info.CRC:08x}",
                             "compressed_bytes": info.compress_size, "crc_verified": True}
            if name != "native-imports.tar.gz" and not name.startswith(TARGET + ".olean"):
                need(info.file_size <= 64 * 1024 * 1024, "oversized textual member: " + name)
                data = archive.read(info)
                data.decode("utf-8")
                texts[name] = data

        required = {"generated-prefix.lean", TARGET + ".lean", "repair.json", "repair_prefix.py",
                    "minimal-repair.patch", "source-binding.json", "setup-authentication.json",
                    "setup-payload-manifest.json", "lean-version.txt", "dependency-pins.json",
                    "commands.json", "native-imports.json", "native-imports.tar.gz", "prefix.json",
                    TARGET + ".olean", "cache.log"}
        required.update(name + "." + suffix for name in STAGES
                        for suffix in ["stdout", "stderr", "resources"])
        need(required <= set(members), "missing result members: " + str(sorted(required - set(members))))
        extra = set(members) - required
        need(all(re.fullmatch(re.escape(TARGET) + r"\.olean\.[A-Za-z0-9_-]+", name)
                 for name in extra), "unexpected extra result members: " + str(sorted(extra)))
        js = lambda name: json.loads(texts[name])
        prefix = js("prefix.json")
        binding = js("source-binding.json")
        need(texts[TARGET + ".lean"] == texts["generated-prefix.lean"] == candidate, "actual candidate bytes")
        for name in ["repair.json", "repair_prefix.py"]:
            need(texts[name] == pinned[REL + "/" + name], "actual pinned repair input: " + name)
        patch = "".join(difflib.unified_diff(original.decode().splitlines(True), candidate.decode().splitlines(True),
                         fromfile="archived/H3Bridge.lean", tofile="lemmas/H3Prefix0366.lean")).encode()
        need(texts["minimal-repair.patch"] == patch, "exact minimal patch")
        expected_binding = {
            "session_id": "sess-20261211-2239-0366", "harness_commit": HEAD, "archive_commit": ARCHIVE,
            "original_sha256": ORIGINAL_SHA, "candidate_sha256": CANDIDATE_SHA,
            "repair_sha256": sha(pinned[REL + "/repair_prefix.py"]),
            "manifest_sha256": sha(pinned[REL + "/repair.json"]),
            "driver_sha256": sha(pinned[REL + "/check.py"]), "patch_sha256": sha(patch),
            "exact_boolean_verifiers_evaluated": False, "stock_verdict": None,
        }
        need(binding == expected_binding, "source-binding record")
        need(js("setup-authentication.json") == expected_setup, "original setup authentication")
        need(js("setup-payload-manifest.json") == expected_payload, "original native payload inventory")
        need(js("dependency-pins.json") == expected_pins, "complete runtime pins")
        version = texts["lean-version.txt"].decode().strip()
        need(re.fullmatch(r"Lean \(version 4\.33\.1, x86_64-unknown-linux-gnu, commit " +
                          LEAN_COMMIT + r", Release\)", version), "exact compiler version")

        commands = js("commands.json")
        need([record["name"] for record in commands] == list(STAGES), "four command order/inventory")
        need(prefix["commands"] == commands, "duplicated command evidence differs")
        cwd = commands[0]["cwd"]
        need(PurePosixPath(cwd).is_absolute() and PurePosixPath(cwd).name == "formal" and
             ".." not in PurePosixPath(cwd).parts, "formal working directory")
        runtime_root = str(PurePosixPath(cwd).parent)
        resource_summary = []
        for record in commands:
            name = record["name"]
            argv, seconds = STAGES[name]
            need(record["cmd"] == argv and record["cwd"] == cwd and record["exit"] == 0,
                 "command/working directory/exit: " + name)
            expected_argv = ["/usr/bin/time", "-v", "-o", runtime_root + "/result/" + name + ".resources",
                             "timeout", "--kill-after=30s", str(seconds) + "s", *argv]
            need(record["executed_argv"] == expected_argv, "actual command wrapper: " + name)
            need(isinstance(record["seconds"], (int, float)) and math.isfinite(record["seconds"]) and
                 0 <= record["seconds"] <= seconds + 40, "elapsed command duration: " + name)
            for suffix in ["stdout", "stderr", "resources"]:
                need(record[suffix] == members[name + "." + suffix]["sha256"], "command stream binding")
            resource = texts[name + ".resources"].decode()
            timed = re.search(r'^\s*Command being timed: "(.*)"$', resource, re.M)
            need(timed and timed[1] == " ".join(expected_argv[4:]), "resource actual command: " + name)
            need(re.search(r"^\s*Exit status: 0\s*$", resource, re.M), "resource exit: " + name)
            rss = re.search(r"^\s*Maximum resident set size \(kbytes\): (\d+)\s*$", resource, re.M)
            need(rss and int(rss[1]) > 0, "resource resident-memory evidence: " + name)
            resource_summary.append({"name": name, "seconds": record["seconds"],
                                     "maximum_resident_kib": int(rss[1]), "exit": 0})
        lean_path = commands[2]["LEAN_PATH"]
        need(isinstance(lean_path, str) and lean_path.endswith(":" + cwd) and
             commands[3]["LEAN_PATH"] == lean_path and ".lake/build/lib/lean" in lean_path,
             "shared genuine compiler/kernel search path")
        need(texts["compile.stderr"] == texts["kernel.stderr"] == b"", "compiler/kernel stderr")
        messages = [json.loads(line) for line in texts["compile.stdout"].decode().splitlines() if line.strip()]
        need(len(messages) == 5 and all(m.get("severity") == "information" for m in messages),
             "strict diagnostics: expected five information messages and no warnings/errors")
        source_lines = candidate.decode().splitlines()
        need([line for line in source_lines if line.startswith("#print axioms ")] ==
             ["#print axioms " + name for name in NAMES], "five source audit commands")
        reports, axioms = [], []
        for name in NAMES:
            line = source_lines.index("#print axioms " + name) + 1
            matches = [m for m in messages if m.get("data", "").startswith("'" + name + "' ") and
                       PurePosixPath(m.get("fileName", "")).name == TARGET + ".lean" and
                       m.get("pos", {}).get("line") == line and m.get("pos", {}).get("column") == 0]
            need(len(matches) == 1, "exact named audit and source position: " + name)
            report = " ".join(matches[0]["data"].split())
            match = re.fullmatch("'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", report)
            if report == "'" + name + "' does not depend on any axioms":
                names = []
            else:
                need(match is not None, "malformed named axiom report")
                names = [v.strip() for v in match[1].split(",") if v.strip()]
                need(len(names) == len(set(names)) and set(names) <= ALLOWED, "unapproved axioms")
            reports.append(report)
            axioms.append({"declaration": name, "source_line": line, "source_column": 0, "axioms": names})
        need(prefix["axioms"] == reports, "receipt axiom reports")
        need(texts["kernel.stdout"].decode().splitlines().count("replaying " + TARGET) == 1,
             "independent kernel replay marker")

        object_rows = prefix["objects"]
        need(len(object_rows) == len({row["path"] for row in object_rows}), "duplicate candidate object")
        object_names = {name for name in members if name.startswith(TARGET + ".olean")}
        need({row["path"] for row in object_rows} == object_names and TARGET + ".olean" in object_names,
             "candidate object inventory")
        for row in object_rows:
            name = safe_name(row["path"])
            need(members[name]["bytes"] == row["bytes"] > 0 and members[name]["sha256"] == row["sha256"],
                 "actual candidate object digest: " + name)
        native = js("native-imports.json")
        native_rows = {row["path"]: row for row in native}
        need(len(native_rows) == len(native), "duplicate native-import row")
        canonical = {".lake/build/lib/lean/" + row["module"].replace(".", "/") + ".olean"
                     for row in expected_pins["ancestors"]}
        need(len(canonical) == 9 and canonical <= set(native_rows), "nine canonical objects")
        fc_base = ".lake/build/lib/lean/FormalConjectures/ErdosProblems/1052.olean"
        fc_names = {fc_base + suffix for suffix in
                    ["", ".hash", ".private", ".private.hash", ".server", ".server.hash"]}
        need(fc_base in native_rows and set(native_rows) <= canonical | fc_names, "native import inventory")
        for path in canonical:
            observed = native_rows[path]
            expected = expected_payload["formal/" + path]
            need(observed["bytes"] == expected["bytes"] and observed["sha256"] == expected["sha256"],
                 "unchanged canonical object: " + path)
        with archive.open("native-imports.tar.gz") as compressed:
            with tarfile.open(fileobj=compressed, mode="r|gz") as tar:
                for member in tar:
                    path = safe_name(member.name)
                    need(member.isfile() and not member.issym() and not member.islnk() and
                         path not in native_tar_members and path in native_rows, "unsafe/unexpected native TAR member")
                    with tar.extractfile(member) as stream:
                        observed = stream_hash(stream, member.size)
                    row = native_rows[path]
                    need(observed["bytes"] == member.size == row["bytes"] > 0 and
                         observed["sha256"] == row["sha256"], "actual native import object: " + path)
                    native_tar_members[path] = observed
        need(set(native_tar_members) == set(native_rows), "missing native TAR objects")
        need(prefix["session_id"] == "sess-20261211-2239-0366" and
             prefix["diagnostic"] == "conditional prefix only; not a solution" and
             prefix["proof_prefix_sha256"] == CANDIDATE_SHA and prefix["warnings"] == 0 and
             prefix["strict_warning_check"] is True and prefix["synchronous_elaboration"] is True,
             "conditional-prefix receipt")
        for field, name in [("source_binding_sha256", "source-binding.json"),
                            ("native_imports_sha256", "native-imports.json"),
                            ("native_objects_archive_sha256", "native-imports.tar.gz")]:
            need(prefix[field] == members[name]["sha256"], "final receipt binding: " + field)
        need(prefix["stock_verdict"] is None and prefix["exact_boolean_verifiers_evaluated"] is False and
             b"theorem OMA.solution" not in candidate, "conditional proof boundary")

    summary = {
        "schema_version": 1, "status": "AUTHENTICATED_HOSTED_CONDITIONAL_PREFIX",
        "session_id": "sess-20261211-2239-0366", "run_id": RUN, "job_id": JOB,
        "run_attempt": ATTEMPT, "harness_commit": HEAD, "archive_commit": ARCHIVE,
        "observed_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "artifact_id": artifact["id"], "artifact_name": artifact["name"],
        "artifact": zip_identity, "metadata_sha256": {k: sha(v) for k, v in metadata_bytes.items()},
        "source": {"path": "lemmas/H3Prefix0366.lean", "bytes": len(candidate),
                   "sha256": CANDIDATE_SHA, "git_blob": git_blob(candidate)},
        "pinned_source_files": {path: {"sha256": sha(data), "git_blob": git_blob(data), "bytes": len(data)}
                                for path, data in pinned.items()},
        "compiler_version": version, "dependency_pins": expected_pins,
        "zip_members": len(members), "all_zip_crcs_verified": True,
        "native_import_files": len(native_tar_members),
        "native_import_objects": sum(not name.endswith(".hash") for name in native_tar_members),
        "native_import_hash_sidecars": sum(name.endswith(".hash") for name in native_tar_members),
        "candidate_objects": object_rows,
        "commands": resource_summary, "named_axioms": axioms, "errors": 0, "warnings": 0,
        "actual_object_bytes_hashed": True, "text_members_to_archive": sorted(texts),
        "boundaries": {"new_local_lean_execution": False, "new_local_kernel_replay": False,
                       "hosted_strict_compile_authenticated": True, "hosted_kernel_replay_authenticated": True,
                       "exact_boolean_verifiers_evaluated": False, "stock_verdict": None,
                       "registered_H3_proved": False, "upstream_submission_or_merge_claimed": False},
        "limitations": ["This authenticates the recorded hosted run using retained GitHub metadata and exact archive bytes.",
                        "It does not rerun Lean or authenticate a full registered solution.",
                        "The two numerical verification obligations remain assumptions of the checked component."]}
    inventory = {"artifact": zip_identity, "zip_members": members,
                 "native_import_tar_members": native_tar_members}
    return summary, inventory, texts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[4])
    parser.add_argument("--packet", type=Path, default=Path(__file__).resolve().parent / f"hosted-{RUN}")
    parser.add_argument("--no-write", action="store_true")
    args = parser.parse_args()
    summary, inventory, texts = authenticate(args.repo.resolve(), args.packet.resolve())
    if not args.no_write:
        raw = args.packet / "raw"
        need(not raw.is_symlink(), "raw output is a symlink")
        raw.mkdir(exist_ok=True)
        for name, data in texts.items():
            dest = raw / safe_name(name)
            need(not dest.is_symlink(), "text output is a symlink")
            dest.write_bytes(data)
        for name, data in [("member-hashes.json", inventory), ("authentication.json", summary)]:
            dest = args.packet / name
            need(not dest.is_symlink(), "JSON output is a symlink")
            dest.write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps({"status": summary["status"], "run": RUN, "job": JOB,
                      "zip_members": summary["zip_members"], "native_objects": summary["native_import_objects"],
                      "source_sha256": CANDIDATE_SHA, "stock_verdict": None,
                      "new_local_lean_execution": False, "outputs_written": not args.no_write}))


if __name__ == "__main__":
    main()
