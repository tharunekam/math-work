#!/usr/bin/env python3
"""Authenticate the recorded E358 collision component result; execute no Lean.

The original GitHub ZIP and raw run/jobs/artifacts responses are inputs.  Every
native object is hashed from the ZIP, but only text members are copied to raw/.
This authenticates hosted verification of four individual-collision lemmas and
their exact contracts.  It supplies no registered H2 or stock-checker verdict.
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
HEAD = "9b1d1e861a344265a10c83fb246be9f4dacf5cd5"
BASE = "effe35af06ac2e01ac83f4a57ce2153e4d4f18fa"
RUN, JOB, ARTIFACT, ATTEMPT = 48897168607, 150378574258, 16580517079, 1
REPOSITORY_ID = 1481102258
WORKFLOW_ID = 450490756
WORKFLOW = ".github/workflows/e358-collision-0366.yml"
WORKFLOW_NAME = "Verify separated Erdős 358 collision length constraints"
WORKFLOW_SHA = "0a0384088e2087d4a7009b26ddb28e17b2a24fa937fea86eb580007e96f1563b"
BRANCH = "swarm/problem-Erdos358.erdos_358"
REL = "verification/erdos358/session-0366/collision/"
DRIVER_SHA = "d256ad3d842bb18bd204c4c77d086d3da6502b7f101dfbb1bb7faf1ebb21f898"
BINDINGS_SHA = "6630001d61b7dd8d746e2fdefbcbcd040ad87a66418e3ebc34ddde368b12bf1d"
ZIP_BYTES = 251491
ZIP_SHA = "7915f03b2094c02e69b31dfaadbe5c99b7a64d74a58b63af494c53f630c63554"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
LEAN_SHA = "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550"
CHECKER_SHA = "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0"
LAKE_MANIFEST_SHA = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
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
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
INJECTION_PATH = "research/math-fleet/workers/w9061630/research/PrimeBlockInjection.lean"
INJECTION_BLOB = "e5f847e62a67c21e0ccbe35fed61e0a8f599a804"
SOURCES = {
    "PrimeBlockInjection": {
        "path": "lemmas/E358Surrogate0366/PrimeBlockInjection.lean", "bytes": 4507,
        "sha256": "a9af86239760b5259bc40765d1a9eced8f3668e43c425077607a6168be552560",
        "origin": "immutable_dependency",
    },
    "E358Collision0366": {
        "path": "lemmas/E358Collision0366.lean", "bytes": 3493,
        "sha256": "7d366c68b8bc9c80f232c149f4a354b880c0fc1c9cc2b654860992e4c86269e1",
        "origin": "new_component",
    },
    "ExpectedTypes": {
        "path": REL + "ExpectedTypes.lean", "bytes": 1258,
        "sha256": "39bc35207568f2507cc66c6ab86b9620faf9a31f8aa7e405df4e219526ee1416",
        "origin": "independent_contracts",
    },
}
NAMES = {
    "PrimeBlockInjection": ["Erdos358PrimeBlocks." + n for n in
        ["total", "blocks", "weight_le_endpoint", "endpoint_mem", "sum_div_le_card"]],
    "E358Collision0366": ["Erdos358PrimeBlocks." + n for n in
        ["separated_length_lt", "total_mod_two", "block_weight_mod_two", "separated_length_gap"]],
    "ExpectedTypes": ["E358Collision0366Expected." + n for n in
        ["separated_length_lt", "total_mod_two", "block_weight_mod_two", "separated_length_gap"]],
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


def invalid_constant(value):
    raise RuntimeError("invalid JSON constant: " + value)


def read_json(data):
    return json.loads(data, object_pairs_hook=unique_object, parse_constant=invalid_constant)


def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path,
                        help="math-work checkout containing the pinned source commits")
    parser.add_argument("--packet", required=True, type=Path,
                        help="directory containing artifact.zip, run.json, jobs.json, artifacts.json")
    args = parser.parse_args()
    repo, packet = args.repo.resolve(), args.packet.resolve()

    metadata_bytes = {name: (packet / name).read_bytes()
                      for name in ["run.json", "jobs.json", "artifacts.json"]}
    run = read_json(metadata_bytes["run.json"])
    jobs = read_json(metadata_bytes["jobs.json"])
    artifacts = read_json(metadata_bytes["artifacts.json"])
    need(run["id"] == RUN and run["run_attempt"] == ATTEMPT, "run identity/attempt")
    need(run["head_sha"] == HEAD and run["head_branch"] == BRANCH, "run source")
    need(run["workflow_id"] == WORKFLOW_ID and run["path"] == WORKFLOW, "workflow identity")
    need(run["name"] == WORKFLOW_NAME and run["event"] == "push", "workflow name/event")
    need(run["repository"]["id"] == REPOSITORY_ID and
         run["repository"]["full_name"] == "tharunekam/math-work", "repository identity")
    need(run["head_repository"]["id"] == REPOSITORY_ID, "head repository")
    need(run["status"] == "completed" and run["conclusion"] == "success", "successful run")
    need(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "complete job inventory")
    job = jobs["jobs"][0]
    need(job["id"] == JOB and job["run_id"] == RUN and job["run_attempt"] == ATTEMPT, "job identity")
    need(job["head_sha"] == HEAD and job["head_branch"] == BRANCH, "job source")
    need(job["name"] == "collision" and job["workflow_name"] == WORKFLOW_NAME, "job workflow")
    need(job["status"] == "completed" and job["conclusion"] == "success", "successful job")
    need(bool(job["steps"]) and all(s["status"] == "completed" and s["conclusion"] == "success"
                                   for s in job["steps"]), "successful job steps")
    need(artifacts["total_count"] == 1 and len(artifacts["artifacts"]) == 1, "artifact inventory")
    artifact = artifacts["artifacts"][0]
    need(artifact["id"] == ARTIFACT and artifact["name"] == f"e358-collision-0366-{RUN}-{ATTEMPT}",
         "artifact identity")
    need(artifact["size_in_bytes"] == ZIP_BYTES and artifact["digest"] == "sha256:" + ZIP_SHA,
         "GitHub artifact digest")
    need(artifact["expired"] is False, "artifact snapshot availability")
    artifact_run = artifact["workflow_run"]
    need(artifact_run["id"] == RUN and artifact_run["head_sha"] == HEAD and
         artifact_run["head_branch"] == BRANCH, "artifact source run")
    need(artifact_run["repository_id"] == REPOSITORY_ID and
         artifact_run["head_repository_id"] == REPOSITORY_ID, "artifact repository")
    raw = (packet / "artifact.zip").read_bytes()
    need(len(raw) == ZIP_BYTES and sha(raw) == ZIP_SHA, "actual original ZIP bytes")

    command_names = [module + "-" + suffix for module in SOURCES
                     for suffix in ["compile", "axioms", "kernel"]]
    native_names = {module + ".olean" for module in SOURCES}
    expected_members = {
        "artifact-manifest.json", "cache.log", "check.py", "commands.json", "lean-version.txt",
        "module-results.json", "runtime-pins.json", "source-authentication.json", "source-bindings.json",
        *native_names,
        *(module + ".lean" for module in SOURCES),
        *("Audit_" + module + ".lean" for module in SOURCES),
        *(name + "." + ext for name in command_names for ext in ["stdout", "stderr", "resources"]),
    }
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        names = archive.namelist()
        need(len(names) == len(set(names)) == 45 and set(names) == expected_members, "complete ZIP inventory")
        for info in archive.infolist():
            name = info.filename
            need(PurePosixPath(name).name == name and not name.startswith(".") and "\\" not in name,
                 "safe flat ZIP path: " + name)
            need(not info.is_dir() and not (info.flag_bits & 1), "regular unencrypted ZIP member")
            need(stat.S_IFMT(info.external_attr >> 16) in {0, stat.S_IFREG}, "non-link ZIP member")
        need(archive.testzip() is None, "all member CRCs")
        files = {name: archive.read(name) for name in names}
    entries = read_json(files["artifact-manifest.json"])["files"]
    need(len(entries) == 44 and len({e["path"] for e in entries}) == 44 and
         {e["path"] for e in entries} == expected_members - {"artifact-manifest.json"}, "full manifest coverage")
    for entry in entries:
        data = files[entry["path"]]
        need(len(data) == entry["bytes"] and sha(data) == entry["sha256"], "member bytes: " + entry["path"])

    def git_bytes(ref, path):
        return subprocess.check_output(["git", "-C", str(repo), "show", ref + ":" + path])

    need(sha(git_bytes(HEAD, WORKFLOW)) == WORKFLOW_SHA, "reviewed committed workflow")
    for name, expected_hash in [("check.py", DRIVER_SHA), ("source-bindings.json", BINDINGS_SHA)]:
        need(files[name] == git_bytes(HEAD, REL + name) and sha(files[name]) == expected_hash,
             "reviewed committed harness: " + name)
    manifest = read_json(files["source-bindings.json"])
    binding = read_json(files["source-authentication.json"])
    need(manifest["session_id"] == SESSION and binding["session_id"] == SESSION, "source session")
    need(manifest["baseline_commit"] == BASE and binding["baseline_commit"] == BASE and
         binding["harness_commit"] == HEAD, "source commit binding")
    need(binding["driver_sha256"] == DRIVER_SHA and binding["manifest_sha256"] == BINDINGS_SHA,
         "driver and manifest binding")
    need(manifest["audit_names"] == NAMES and binding["audit_names"] == NAMES, "exact audited names")
    for record in [manifest, binding]:
        need(record["registered_H2_proved"] is False and record["stock_verdict"] is None,
             "source component boundary")
    need([row["module"] for row in manifest["sources"]] == list(SOURCES), "manifest source order")
    need([row["module"] for row in binding["sources"]] == list(SOURCES), "bound source order")
    for row, bound in zip(manifest["sources"], binding["sources"]):
        module = row["module"]
        expected = SOURCES[module]
        candidate = files[module + ".lean"]
        need(candidate == git_bytes(HEAD, expected["path"]), "committed source: " + module)
        need(len(candidate) == expected["bytes"] and sha(candidate) == expected["sha256"],
             "reviewed exact source bytes: " + module)
        need(row["candidate_path"] == expected["path"] and row["candidate_sha256"] == expected["sha256"] and
             row["candidate_bytes"] == expected["bytes"] and row["origin"] == expected["origin"], "source manifest row")
        need(all(bound[key] == value for key, value in row.items()), "complete source-row binding")
        need(not re.search(rb"\b(?:sorry|admit|axiom)\b", candidate) and
             not re.search(rb"^\s*(?:unsafe|opaque)\b", candidate, re.M), "source placeholders/custom axioms")
        generated = ("import " + module + "\n\n" + "\n".join("#print axioms " + n for n in NAMES[module]) + "\n").encode()
        need(files["Audit_" + module + ".lean"] == generated, "regenerated exact audit: " + module)
        need(bound["audit_source_sha256"] == sha(generated) and bound["public_names"] == NAMES[module],
             "audit binding: " + module)
        need(bound["baseline_signature_comparison"] ==
             ("identical immutable bytes" if module == "PrimeBlockInjection" else None), "signature comparison scope")
        if module == "PrimeBlockInjection":
            original = git_bytes(BASE, INJECTION_PATH)
            blob = hashlib.sha1(b"blob " + str(len(original)).encode() + b"\0" + original).hexdigest()
            need(original == candidate and blob == INJECTION_BLOB, "immutable original prefix dependency")
            need(row["original_commit"] == BASE and row["original_path"] == INJECTION_PATH and
                 row["original_blob"] == INJECTION_BLOB and row["original_sha256"] == expected["sha256"],
                 "original source identity")

    runtime = read_json(files["runtime-pins.json"])
    need(runtime["formal_conjectures"] == FC and runtime["mathlib"] == PACKAGES["mathlib"], "environment source pins")
    expected_version = f"Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit {LEAN}, Release)"
    need(runtime["lean_version"] == expected_version and files["lean-version.txt"].decode().strip() == expected_version,
         "exact compiler version")
    need(runtime["lean_sha256"] == LEAN_SHA and runtime["leanchecker_sha256"] == CHECKER_SHA, "runtime binary pins")
    need(runtime["lake_manifest_sha256"] == LAKE_MANIFEST_SHA and runtime["packages"] == PACKAGES,
         "all nine dependency pins and committed manifest")

    commands = read_json(files["commands.json"])
    need([command["name"] for command in commands] == command_names, "all nine commands in dependency order")
    lean_path = [WORK + "/formal/.lake/packages/" + name + "/.lake/build/lib/lean" for name in PACKAGES]
    lean_path += [WORK + "/formal/.lake/build/lib/lean", "/home/runner/work/_temp/lean-4.33.1-linux/lib/lean", WORK + "/stage"]
    summaries = []
    reports = {}
    for command in commands:
        name = command["name"]
        module, suffix = name.rsplit("-", 1)
        if suffix == "compile":
            argv = ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json", "-o", module + ".olean", module + ".lean"]
        elif suffix == "axioms":
            argv = ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json", "Audit_" + module + ".lean"]
        else:
            argv = ["leanchecker", "-v", module]
        timeout = "300s" if suffix == "axioms" else "600s"
        executed = ["/usr/bin/time", "-v", "-o", WORK + "/result/" + name + ".resources",
                    "timeout", "--kill-after=30s", timeout, *argv]
        need(command["argv"] == argv and command["executed_argv"] == executed, "actual exact command: " + name)
        need(command["cwd"] == WORK + "/stage" and command["LEAN_PATH"].split(":") == lean_path,
             "actual cwd/import path: " + name)
        need(command["exit_code"] == 0 and math.isfinite(command["seconds"]) and command["seconds"] > 0,
             "successful command and measured duration: " + name)
        for ext in ["stdout", "stderr", "resources"]:
            need(sha(files[name + "." + ext]) == command[ext + "_sha256"], "actual stream hash: " + name + "." + ext)
        need(files[name + ".stderr"] == b"", "empty error stream: " + name)
        resources = files[name + ".resources"].decode().splitlines()
        need(resources.count('\tCommand being timed: "' + " ".join(executed[4:]) + '"') == 1,
             "actual timed command: " + name)
        need(resources.count("\tExit status: 0") == 1 and
             len([line for line in resources if "Exit status:" in line]) == 1, "resource exit status: " + name)
        rss = [re.fullmatch(r"\s*Maximum resident set size \(kbytes\): (\d+)", line) for line in resources]
        rss = [int(match[1]) for match in rss if match]
        need(len(rss) == 1 and rss[0] > 0, "measured peak resident memory: " + name)
        if suffix == "kernel":
            need(files[name + ".stdout"].decode().splitlines().count("replaying " + module) == 1,
                 "independent kernel replay marker: " + name)
        else:
            messages = [read_json(line) for line in files[name + ".stdout"].splitlines() if line.strip()]
            need(all(message.get("severity") == "information" for message in messages), "zero warnings/errors: " + name)
            if suffix == "axioms":
                reports[module] = messages
        summaries.append({"name": name, "argv": argv, "executed_argv": executed, "exit_code": 0,
                          "seconds": command["seconds"], "maximum_resident_set_KiB": rss[0],
                          "stdout_sha256": command["stdout_sha256"], "stderr_sha256": command["stderr_sha256"],
                          "resources_sha256": command["resources_sha256"]})

    result = read_json(files["module-results.json"])
    need(result["session_id"] == SESSION and result["status"] == "ACCEPTED_RESEARCH", "complete research result")
    need(result["registered_H2_proved"] is False and result["stock_verdict"] is None, "no H2/stock verdict")
    need(result["scope"] == "individual separated-collision length constraints only", "exact mathematical boundary")
    need(result["source_authentication_sha256"] == sha(files["source-authentication.json"]) and
         result["runtime_pins_sha256"] == sha(files["runtime-pins.json"]), "final receipt source/runtime hashes")
    need([row["module"] for row in result["modules"]] == list(SOURCES), "complete accepted module inventory")
    object_inventory, axiom_inventory = [], []
    for module in result["modules"]:
        name = module["module"]
        need(module["source_sha256"] == SOURCES[name]["sha256"], "accepted exact source")
        need(module["status"] == "ACCEPTED_RESEARCH" and module["warnings"] == 0 and
             all(module[key] is True for key in ["strict_warning_check", "synchronous_elaboration", "independent_kernel"]),
             "complete strict module gates")
        need([record["name"] for record in module["axioms"]] == NAMES[name] and
             len(reports[name]) == len(NAMES[name]), "exact named axiom report inventory")
        for offset, record in enumerate(module["axioms"], start=3):
            full = record["name"]
            matches = [message for message in reports[name]
                       if message.get("severity") == "information" and
                       Path(message.get("fileName", "")).name == "Audit_" + name + ".lean" and
                       message.get("pos") == {"line": offset, "column": 0} and
                       message.get("data", "").startswith("'" + full + "' ")]
            need(len(matches) == 1, "unique exact report position: " + full)
            report = " ".join(matches[0]["data"].split())
            match = re.fullmatch("'" + re.escape(full) + r"' depends on axioms: \[([^\]]*)\]", report)
            no_axioms = report == "'" + full + "' does not depend on any axioms"
            need(no_axioms or match is not None, "axiom report syntax: " + full)
            used = [] if no_axioms else [value.strip() for value in match[1].split(",") if value.strip()]
            need(set(used) <= ALLOWED_AXIOMS and used == record["axioms"] and
                 report == record["report"] and record["line"] == offset, "permitted actual axioms: " + full)
            axiom_inventory.append({"name": full, "axioms": used, "file": "Audit_" + name + ".lean",
                                    "line": offset, "column": 0})
        need(len(module["objects"]) == 1 and module["objects"][0]["path"] == name + ".olean", "exact native object inventory")
        obj = module["objects"][0]
        need(len(files[obj["path"]]) == obj["bytes"] and sha(files[obj["path"]]) == obj["sha256"],
             "actual native object bytes: " + name)
        object_inventory.append(obj)
    need(len(axiom_inventory) == 13 and len(object_inventory) == 3, "complete audits and native objects")

    member_inventory = [{"path": name, "bytes": len(files[name]), "sha256": sha(files[name]),
                         "kind": "native_object" if name in native_names else "text"} for name in sorted(files)]
    text_names = sorted(set(files) - native_names)
    for name in text_names:
        files[name].decode("utf-8")
    member_receipt = {"artifact_id": ARTIFACT, "artifact_sha256": ZIP_SHA,
                      "native_objects_hashed_from_original_ZIP": True, "members": member_inventory}
    member_bytes = json_bytes(member_receipt)
    receipt = {
        "session_id": SESSION, "status": "AUTHENTICATED_RESEARCH_COMPONENT",
        "scope": "individual separated-collision length constraints only",
        "source_commit": HEAD, "baseline_commit": BASE, "workflow": WORKFLOW,
        "workflow_sha256": WORKFLOW_SHA, "driver_sha256": DRIVER_SHA,
        "authenticator_sha256": sha(Path(__file__).read_bytes()),
        "run_id": RUN, "job_id": JOB, "run_attempt": ATTEMPT, "artifact_id": ARTIFACT,
        "artifact_bytes": ZIP_BYTES, "artifact_sha256": ZIP_SHA,
        "ZIP_members_checked": len(files), "manifest_entries_checked": len(entries),
        "ZIP_CRCs_checked": True, "safe_flat_members_checked": True,
        "raw_metadata_sha256": {name: sha(value) for name, value in metadata_bytes.items()},
        "sources": SOURCES, "runtime_pins": runtime,
        "strict_compile_commands": 3, "independent_kernel_commands": 3,
        "public_axiom_reports_checked": len(axiom_inventory), "axioms": axiom_inventory,
        "commands": summaries, "objects_hashed_from_ZIP": object_inventory,
        "member_hashes_sha256": sha(member_bytes), "text_members_extracted": text_names,
        "native_objects_extracted": False, "registered_H2_proved": False,
        "stock_verdict": None, "local_Lean_execution": False,
        "boundary": "Offline authentication of the recorded hosted verification; no new Lean execution, registered counting proof, or upstream submission.",
    }
    raw_dir = packet / "raw"
    need(not raw_dir.is_symlink(), "raw output is not a link")
    if raw_dir.exists():
        need({path.name for path in raw_dir.iterdir()} <= set(text_names), "no unrelated raw output files")
    raw_dir.mkdir(exist_ok=True)
    for name in text_names:
        path = raw_dir / name
        need(not path.is_symlink(), "raw output file is not a link")
        if path.exists():
            need(path.read_bytes() == files[name], "existing raw text differs: " + name)
        else:
            path.write_bytes(files[name])
    for name, content in [("member-hashes.json", member_bytes), ("authentication.json", json_bytes(receipt))]:
        path = packet / name
        need(not path.is_symlink(), "receipt output is not a link")
        path.write_bytes(content)
    print(json.dumps({key: receipt[key] for key in ["status", "source_commit", "run_id", "job_id", "artifact_id",
                                                   "artifact_sha256", "ZIP_members_checked", "public_axiom_reports_checked",
                                                   "strict_compile_commands", "independent_kernel_commands",
                                                   "registered_H2_proved", "stock_verdict", "local_Lean_execution"]}, indent=2))


if __name__ == "__main__":
    need(__debug__, "optimized Python is not supported")
    main()
