#!/usr/bin/env python3
"""Authenticate an original E358 hosted artifact offline; execute no Lean.

Adapted from the accepted session-0366 collision authenticator.  Inputs are the
original ZIP, complete raw GitHub metadata, and independently observed expected
run/job/artifact identities and ZIP digest.  Only reviewed immutable source
profiles below are accepted.  Every ZIP member, including native companions,
is streamed and hashed; nothing is extracted.  An optional output JSON is
written only after all checks finish.  Failed command prefixes require an
explicit flag and can never produce an accepted-component review.
"""

import argparse
import hashlib
import json
import math
import re
import stat
import subprocess
import zipfile
from pathlib import Path, PurePosixPath

SESSION = "sess-20261211-2244-a0bd"
BASE = "d05125657621bfce2c8e623f671b22333ce5a994"
REPOSITORY = "tharunekam/math-work"
REPOSITORY_ID = 1481102258
WORKFLOW_ID = 450578823
WORKFLOW = ".github/workflows/e358-a0bd.yml"
WORKFLOW_NAME = "Verify Erdős 358 bounded collision count a0bd"
WORKFLOW_SHA = "f44fb2c50ff113ecf27de1478a3952e428563ce346933a19c9b60f2096cb4b45"
BRANCH = "swarm/problem-Erdos358.erdos_358"
REL = "verification/erdos358/session-a0bd/"
DRIVER_SHA = "2e912fb480a4b1330c8331d91dd659efceb2d56212631363a447aa5ccc912a53"
CONTRACT_SHA = "8ac9104401d362db5fa03ca2c7eccb2d4e60d787b89cc67c06f2999de5b7fae1"
SCOPE = "linear first moment and bounded-short-side collision count only"
# These hashes freeze the complete source inventory for each reviewed attempt.
PROFILES = {
    "fba203b2146b6a77d0fe2155f2d8ac770a1833ad": {
        "run": 48912277646,
        "bindings": "80226415debf54f5ae2ab50cb3899fb65b4675b00e36ff67704dbe12ae9f05ae",
        "failed_only": True,
    },
    "30283256abb5cf5f84d600c497ed6e6072ef387e": {
        "run": 48913253790,
        "bindings": "232c2c456d40fb7879931af2af32e8c944431a3945e252f8724ba67e291892c3",
        "failed_only": True,
    },
    "16a0524feae482726507eb286b431e6ca61a9d78": {
        "run": 48914011456,
        "bindings": "eabe75934cfb76062dfacf910ecc17f543834e3cbcce4a92cdf64bf46fb4b11b",
        "failed_only": True,
    },
    "cbe6fe61d0df1d47a390160635548a4e137e4d87": {
        "run": 48914670511,
        "bindings": "a16bc9cd838f86164f74c89f754b129ac2a16e907ffdfa0b10fce3349d2b5465",
        "failed_only": False,
    },
}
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
DEPENDENCIES = {
    "PrimeBlockInjection": {
        "path": "lemmas/E358Surrogate0366/PrimeBlockInjection.lean",
        "blob": "e5f847e62a67c21e0ccbe35fed61e0a8f599a804",
        "imports": ["import Mathlib"],
    },
    "PrimeBlockUpper": {
        "path": "lemmas/E358Surrogate0366/PrimeBlockUpper.lean",
        "blob": "34b1da1097b16ae4d5e8bcb0931bb92943a89ee6",
        "imports": ["import PrimeBlockInjection"],
    },
    "E358Collision0366": {
        "path": "lemmas/E358Collision0366.lean",
        "blob": "51cb6a6f8e7d6bcb930332dbcf733878d73d39fd",
        "imports": ["import PrimeBlockInjection"],
    },
}
NEW_IMPORTS = {
    "E358A0bd.FirstMoment": ["import PrimeBlockUpper", "import Mathlib.NumberTheory.Chebyshev",
                            "import Mathlib.NumberTheory.Harmonic.Bounds"],
    "E358A0bd.ShortCollisions": ["import E358Collision0366", "import E358A0bd.FirstMoment"],
    "E358A0bd.ExpectedTypes": ["import E358A0bd.ShortCollisions"],
}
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
MODULES = list(NAMES)


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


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


def module_file(name, suffix=".lean"):
    return str(PurePosixPath(*name.split(".")).with_suffix(suffix))


def audit_file(name):
    return "Audit_" + name.replace(".", "_") + ".lean"


def public_names(text):
    pattern = r"(?m)^(?P<mods>(?:(?:private|noncomputable)\s+)*)(?:theorem|lemma|def)\s+(?P<name>[A-Za-z0-9_'.]+)\b"
    return [m["name"] for m in re.finditer(pattern, text) if "private" not in m["mods"].split()]


def authenticate(repo, packet, expected, allow_failed_prefix=False):
    repo, packet = Path(repo).resolve(), Path(packet).resolve()
    head = expected["head"]
    need(head in PROFILES, "unreviewed source head")
    profile = PROFILES[head]
    need(expected["run"] == profile["run"], "reviewed source/run pair")
    for name in ["run", "job", "artifact", "attempt", "zip_bytes"]:
        need(type(expected[name]) is int and expected[name] > 0, "positive expected identity: " + name)
    need(re.fullmatch(r"[0-9a-f]{64}", expected["zip_sha256"]), "expected ZIP digest format")

    combined = packet / "metadata.json"
    if combined.exists():
        metadata_bytes = {"metadata.json": combined.read_bytes()}
        metadata = read_json(metadata_bytes["metadata.json"])
        need(set(metadata) == {"run", "jobs", "artifacts"}, "complete raw metadata bundle")
    else:
        metadata_bytes = {name: (packet / name).read_bytes() for name in ["run.json", "jobs.json", "artifacts.json"]}
        metadata = {name[:-5]: read_json(data) for name, data in metadata_bytes.items()}
    run, jobs, artifacts = (metadata[name] for name in ["run", "jobs", "artifacts"])
    need(run["id"] == expected["run"] and run["run_attempt"] == expected["attempt"], "run identity/attempt")
    need(run["head_sha"] == head and run["head_branch"] == BRANCH, "run source")
    need(run["workflow_id"] == WORKFLOW_ID and run["path"] == WORKFLOW, "workflow identity")
    need(run["name"] == WORKFLOW_NAME and run["event"] == "push", "workflow name/event")
    need(run["repository"]["id"] == REPOSITORY_ID and run["repository"]["full_name"] == REPOSITORY,
         "repository identity")
    need(run["head_repository"]["id"] == REPOSITORY_ID and
         run["head_repository"]["full_name"] == REPOSITORY, "head repository")
    need(run["status"] == "completed", "completed run required")
    success = run["conclusion"] == "success"
    need(success or (allow_failed_prefix and run["conclusion"] == "failure"), "successful run or explicit failed-prefix mode")
    need(not success or not profile["failed_only"], "historically failed source cannot be accepted")
    need(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "complete job inventory")
    job = jobs["jobs"][0]
    need(job["id"] == expected["job"] and job["run_id"] == expected["run"] and
         job["run_attempt"] == expected["attempt"], "job identity")
    need(job["head_sha"] == head and job["head_branch"] == BRANCH, "job source")
    need(job["name"] == "counting" and job["workflow_name"] == WORKFLOW_NAME, "job workflow")
    need(job["status"] == "completed" and job["conclusion"] == run["conclusion"], "job conclusion")
    steps = job["steps"]
    need(bool(steps) and all(s["status"] == "completed" for s in steps), "completed job steps")
    check_step = "Strictly compile, audit all named declarations and replay all six modules"
    required_steps = [
        "Read the claimed collision source and independent contracts",
        "Read the immutable released dependency sources",
        "Authenticate the exact sources, public exports and independent contracts",
        "Read the exact pinned Formal Conjectures environment",
        "Install and authenticate Lean 4.33.1", "Restore the pinned Mathlib cache",
        "Preserve every source, command, diagnostic, receipt and native object",
    ]
    for name in required_steps:
        matches = [s for s in steps if s["name"] == name]
        need(len(matches) == 1 and matches[0]["conclusion"] == "success", "successful required workflow step: " + name)
    matches = [s for s in steps if s["name"] == check_step]
    need(len(matches) == 1 and matches[0]["conclusion"] == run["conclusion"], "actual verification step")
    if success:
        need(all(s["conclusion"] == "success" for s in steps), "all successful job steps")
    else:
        need([s["name"] for s in steps if s["conclusion"] == "failure"] == [check_step], "failure is confined to verification")
        need(all(s["conclusion"] in {"success", "failure", "skipped"} for s in steps), "known failed-step states")
    need(artifacts["total_count"] == 1 and len(artifacts["artifacts"]) == 1, "complete artifact inventory")
    artifact = artifacts["artifacts"][0]
    need(artifact["id"] == expected["artifact"] and
         artifact["name"] == f"e358-a0bd-{expected['run']}-{expected['attempt']}", "artifact identity")
    need(artifact["size_in_bytes"] == expected["zip_bytes"] and
         artifact["digest"] == "sha256:" + expected["zip_sha256"], "GitHub artifact size/digest")
    need(artifact["expired"] is False, "artifact availability in captured metadata")
    linked_run = artifact["workflow_run"]
    need(linked_run["id"] == expected["run"] and linked_run["head_sha"] == head and
         linked_run["head_branch"] == BRANCH, "artifact source run")
    need(linked_run["repository_id"] == REPOSITORY_ID and
         linked_run["head_repository_id"] == REPOSITORY_ID, "artifact repository")
    zip_path = packet / "artifact.zip"
    need(zip_path.stat().st_size == expected["zip_bytes"] and file_sha(zip_path) == expected["zip_sha256"],
         "actual original ZIP size/digest")

    allowed_native = {module_file(m, ".olean") + suffix for m in MODULES for suffix in ["", ".private", ".server"]}
    files, inventory = {}, {}
    with zipfile.ZipFile(zip_path) as archive:
        infos = archive.infolist()
        need(len(infos) == len({i.filename for i in infos}), "unique ZIP member names")
        for info in infos:
            name = info.filename
            path = PurePosixPath(name)
            need(name == str(path) and not path.is_absolute() and
                 all(p not in {"", ".", ".."} and not p.startswith(".") for p in path.parts) and
                 "\\" not in name and ":" not in name, "safe normalized ZIP member: " + name)
            need(not info.is_dir() and not (info.flag_bits & 1), "regular unencrypted ZIP member")
            need(stat.S_IFMT(info.external_attr >> 16) in {0, stat.S_IFREG}, "non-link ZIP member")
            digest, count, pieces = hashlib.sha256(), 0, []
            with archive.open(info) as stream:
                while True:
                    chunk = stream.read(1024 * 1024)
                    if not chunk:
                        break
                    digest.update(chunk)
                    count += len(chunk)
                    if name not in allowed_native:
                        need(count <= 64 * 1024 * 1024, "bounded text member: " + name)
                        pieces.append(chunk)
            need(count == info.file_size, "complete streamed member and CRC: " + name)
            inventory[name] = {"path": name, "bytes": count, "sha256": digest.hexdigest(),
                               "kind": "native_object" if name in allowed_native else "text"}
            if name not in allowed_native:
                files[name] = b"".join(pieces)
                files[name].decode("utf-8")
    need("artifact-manifest.json" in files, "artifact manifest present")
    entries = read_json(files["artifact-manifest.json"])["files"]
    need(len(entries) == len({e["path"] for e in entries}) and
         {e["path"] for e in entries} == set(inventory) - {"artifact-manifest.json"}, "complete manifest coverage")
    for entry in entries:
        actual = inventory[entry["path"]]
        need(entry["bytes"] == actual["bytes"] and entry["sha256"] == actual["sha256"], "manifest member hash: " + entry["path"])

    def git_bytes(ref, path):
        return subprocess.check_output(["git", "-C", str(repo), "show", ref + ":" + path])

    need(sha(git_bytes(head, WORKFLOW)) == WORKFLOW_SHA, "reviewed immutable workflow")
    for name, frozen in [("check.py", DRIVER_SHA), ("source-bindings.json", profile["bindings"])]:
        need(files[name] == git_bytes(head, REL + name) and sha(files[name]) == frozen, "reviewed immutable harness: " + name)
    manifest, binding = (read_json(files[name]) for name in ["source-bindings.json", "source-authentication.json"])
    need(manifest["session_id"] == SESSION and binding["session_id"] == SESSION, "source session")
    need(manifest["baseline_commit"] == BASE and binding["baseline_commit"] == BASE and
         binding["harness_commit"] == head, "source commit binding")
    need(binding["driver_sha256"] == DRIVER_SHA and binding["manifest_sha256"] == profile["bindings"], "driver/manifest receipt binding")
    need(manifest["audit_names"] == NAMES and binding["audit_names"] == NAMES, "all 22 audited names")
    need(binding["scope"] == SCOPE, "exact source scope")
    for record in [manifest, binding]:
        need(record["registered_H2_proved"] is False and record["stock_verdict"] is None, "source component boundary")
        need([row["module"] for row in record["sources"]] == MODULES, "six sources in dependency order")
    source_rows = {}
    for row, bound in zip(manifest["sources"], binding["sources"]):
        name = row["module"]
        candidate = files[module_file(name)]
        dependency = DEPENDENCIES.get(name)
        candidate_path = dependency["path"] if dependency else "lemmas/" + module_file(name)
        imports = dependency["imports"] if dependency else NEW_IMPORTS[name]
        origin = "immutable_dependency" if dependency else ("independent_contracts" if name.endswith(".ExpectedTypes") else "new_component")
        need(row["candidate_path"] == candidate_path and row["origin"] == origin and row["imports"] == imports, "reviewed source shape: " + name)
        need(candidate == git_bytes(head, candidate_path), "committed candidate source: " + name)
        need(len(candidate) == row["candidate_bytes"] and sha(candidate) == row["candidate_sha256"] and
             blob(candidate) == row["candidate_blob"], "frozen source bytes/hash/blob: " + name)
        need(all(bound[key] == value for key, value in row.items()), "complete source-row binding: " + name)
        text = candidate.decode()
        need([line for line in text.splitlines() if line.startswith("import ")] == imports, "exact source imports: " + name)
        need(public_names(text) == [n.rsplit(".", 1)[1] for n in NAMES[name]], "all public declarations audited: " + name)
        need(not re.search(r"\b(?:sorry|admit|axiom)\b", text) and
             not re.search(r"^\s*(?:unsafe|opaque|#eval|#print)\b", text, re.M), "source placeholder/unsupported command scan")
        generated = ("import " + name + "\n\n" + "\n".join("#print axioms " + n for n in NAMES[name]) + "\n").encode()
        need(files[audit_file(name)] == generated and bound["audit_source_sha256"] == sha(generated) and
             bound["public_names"] == NAMES[name], "regenerated exact axiom audit: " + name)
        need(bound["baseline_signature_comparison"] == ("identical immutable bytes" if dependency else None), "signature-comparison boundary")
        if dependency:
            original = git_bytes(BASE, dependency["path"])
            need(original == candidate and blob(original) == dependency["blob"], "immutable dependency source: " + name)
            need(row["original_commit"] == BASE and row["original_path"] == dependency["path"] and
                 row["original_blob"] == dependency["blob"], "dependency origin binding")
        source_rows[name] = row
    need(sha(files[module_file("E358A0bd.ExpectedTypes")]) == CONTRACT_SHA, "four independently stated exact contracts")

    runtime = read_json(files["runtime-pins.json"])
    need(runtime["formal_conjectures"] == FC and runtime["mathlib"] == PACKAGES["mathlib"], "environment source pins")
    version = f"Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit {LEAN}, Release)"
    need(runtime["lean_version"] == version and files["lean-version.txt"].decode().strip() == version, "exact Lean version")
    need(runtime["lean_sha256"] == LEAN_SHA and runtime["leanchecker_sha256"] == CHECKER_SHA, "runtime binary hashes")
    need(runtime["lake_manifest_sha256"] == LAKE_MANIFEST_SHA and runtime["packages"] == PACKAGES, "all dependency pins")

    commands = read_json(files["commands.json"])
    all_names = [m + "-" + s for m in MODULES for s in ["compile", "axioms", "kernel"]]
    names = [c["name"] for c in commands]
    need(bool(commands) and names == all_names[:len(names)], "actual commands form the exact dependency-ordered prefix")
    if success:
        need(len(commands) == 18 and "failure.json" not in files, "all 18 commands without failure receipt")
    else:
        need(len(commands) <= 18 and commands[-1]["exit_code"] != 0 and
             all(c["exit_code"] == 0 for c in commands[:-1]), "single terminal nonzero command")
        failure = read_json(files["failure.json"])
        need(failure == {"mode": "check", "exception": "RuntimeError",
                         "message": names[-1] + " returned " + str(commands[-1]["exit_code"])}, "honest terminal command-failure receipt")
    lean_path = [WORK + "/formal/.lake/packages/" + n + "/.lake/build/lib/lean" for n in PACKAGES]
    lean_path += [WORK + "/formal/.lake/build/lib/lean", "/home/runner/work/_temp/lean-4.33.1-linux/lib/lean", WORK + "/stage"]
    summaries, reports, failed_diagnostics = [], {}, []
    for index, command in enumerate(commands):
        name = command["name"]
        module, suffix = name.rsplit("-", 1)
        if suffix == "compile":
            argv = ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json", "-o", module_file(module, ".olean"), module_file(module)]
        elif suffix == "axioms":
            argv = ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json", audit_file(module)]
        else:
            argv = ["leanchecker", "-v", module]
        limit = "300s" if suffix == "axioms" else "600s"
        executed = ["/usr/bin/time", "-v", "-o", WORK + "/result/" + name + ".resources", "timeout", "--kill-after=30s", limit, *argv]
        need(command["argv"] == argv and command["executed_argv"] == executed, "actual exact command: " + name)
        need(command["cwd"] == WORK + "/stage" and command["LEAN_PATH"].split(":") == lean_path, "actual source/import paths: " + name)
        terminal_failure = not success and index == len(commands) - 1
        need(type(command["exit_code"]) is int and (terminal_failure or command["exit_code"] == 0), "actual command exit: " + name)
        need(type(command["seconds"]) in {int, float} and math.isfinite(command["seconds"]) and command["seconds"] > 0, "measured duration: " + name)
        for suffix_stream in ["stdout", "stderr", "resources"]:
            need(sha(files[name + "." + suffix_stream]) == command[suffix_stream + "_sha256"], "actual stream hash: " + name + "." + suffix_stream)
        resources = files[name + ".resources"].decode().splitlines()
        need(resources.count('\tCommand being timed: "' + " ".join(executed[4:]) + '"') == 1, "actual timed command: " + name)
        need(resources.count("\tExit status: " + str(command["exit_code"])) == 1 and
             len([line for line in resources if "Exit status:" in line]) == 1, "resource exit status: " + name)
        rss = [re.fullmatch(r"\s*Maximum resident set size \(kbytes\): (\d+)", line) for line in resources]
        rss = [int(m[1]) for m in rss if m]
        need(len(rss) == 1 and rss[0] > 0, "measured peak memory: " + name)
        if not terminal_failure:
            need(files[name + ".stderr"] == b"", "empty error stream: " + name)
        if suffix == "kernel":
            if not terminal_failure:
                need(files[name + ".stdout"].decode().splitlines().count("replaying " + module) == 1, "independent kernel replay: " + module)
        else:
            messages = [read_json(line) for line in files[name + ".stdout"].splitlines() if line.strip()]
            if terminal_failure:
                failed_diagnostics = messages
            else:
                need(all(m.get("severity") == "information" for m in messages), "zero compiler warnings/errors: " + name)
                if suffix == "axioms":
                    reports[module] = messages
        summaries.append({**command, "maximum_resident_set_KiB": rss[0], "terminal_failure": terminal_failure})

    result = read_json(files["module-results.json"])
    need(result["registered_H2_proved"] is False and result["stock_verdict"] is None, "no registered H2 or stock verdict")
    completed_count = 6 if success else (len(commands) - 1) // 3
    need([r["module"] for r in result["modules"]] == MODULES[:completed_count], "exact fully verified module prefix")
    if success:
        need(result["session_id"] == SESSION and result["status"] == "ACCEPTED_RESEARCH" and result["scope"] == SCOPE,
             "complete scoped research receipt")
        need(result["source_authentication_sha256"] == sha(files["source-authentication.json"]) and
             result["runtime_pins_sha256"] == sha(files["runtime-pins.json"]), "final source/runtime receipt hashes")
    else:
        need(result["status"] == "IN_PROGRESS", "failed prefix is not accepted")
    object_inventory, axiom_inventory = [], []
    for module in result["modules"]:
        name = module["module"]
        need(module["source_sha256"] == source_rows[name]["candidate_sha256"], "verified source hash")
        need(module["status"] == "ACCEPTED_RESEARCH" and module["warnings"] == 0 and
             all(module[k] is True for k in ["strict_warning_check", "synchronous_elaboration", "independent_kernel"]), "complete per-module gates")
        need([r["name"] for r in module["axioms"]] == NAMES[name] and len(reports[name]) == len(NAMES[name]), "exact axiom report inventory")
        for line, record in enumerate(module["axioms"], start=3):
            full = record["name"]
            matches = [m for m in reports[name] if m.get("severity") == "information" and
                       PurePosixPath(m.get("fileName", "")).name == audit_file(name) and
                       m.get("pos") == {"line": line, "column": 0} and m.get("data", "").startswith("'" + full + "' ")]
            need(len(matches) == 1, "unique exact named report position: " + full)
            text = " ".join(matches[0]["data"].split())
            match = re.fullmatch("'" + re.escape(full) + r"' depends on axioms: \[([^\]]*)\]", text)
            empty = text == "'" + full + "' does not depend on any axioms"
            need(empty or match is not None, "actual axiom syntax: " + full)
            used = [] if empty else [v.strip() for v in match[1].split(",") if v.strip()]
            need(set(used) <= ALLOWED_AXIOMS and used == record["axioms"] and text == record["report"] and
                 record["line"] == line, "standard-only actual axioms: " + full)
            axiom_inventory.append({"name": full, "axioms": used, "file": audit_file(name), "line": line, "column": 0})
        objects = module["objects"]
        object_paths = [o["path"] for o in objects]
        need(object_paths == sorted(set(object_paths)) and module_file(name, ".olean") in object_paths,
             "unique native objects including primary object: " + name)
        allowed = {module_file(name, ".olean") + s for s in ["", ".private", ".server"]}
        need(set(object_paths) <= allowed, "only exact module companions: " + name)
        for obj in objects:
            actual = inventory[obj["path"]]
            need(obj["bytes"] == actual["bytes"] and obj["sha256"] == actual["sha256"] and actual["bytes"] > 0,
                 "actual streamed native object: " + obj["path"])
            object_inventory.append(obj)
    native_paths = {o["path"] for o in object_inventory}
    need(native_paths == set(inventory) & allowed_native, "all and only receipt-listed native objects")
    expected_members = {
        "artifact-manifest.json", "cache.log", "check.py", "commands.json", "lean-version.txt", "module-results.json",
        "runtime-pins.json", "source-authentication.json", "source-bindings.json",
        *(module_file(m) for m in MODULES), *(audit_file(m) for m in MODULES), *native_paths,
        *(n + "." + s for n in names for s in ["stdout", "stderr", "resources"]),
    }
    if not success:
        expected_members.add("failure.json")
    need(set(inventory) == expected_members, "complete exact ZIP member inventory")
    expected_reports = sum(len(NAMES[m]) for m in MODULES[:completed_count])
    need(len(axiom_inventory) == expected_reports and (not success or expected_reports == 22), "complete 22-report gate or honest prefix")
    return {
        "session_id": SESSION,
        "status": "AUTHENTICATED_RESEARCH_COMPONENT" if success else "AUTHENTICATED_FAILED_PREFIX",
        "accepted_research_component": success, "scope": SCOPE,
        "source_commit": head, "baseline_commit": BASE, "workflow": WORKFLOW, "workflow_sha256": WORKFLOW_SHA,
        "driver_sha256": DRIVER_SHA, "source_bindings_sha256": profile["bindings"],
        "authenticator_sha256": file_sha(Path(__file__)),
        "run_id": expected["run"], "job_id": expected["job"], "artifact_id": expected["artifact"], "run_attempt": expected["attempt"],
        "artifact_bytes": expected["zip_bytes"], "artifact_sha256": expected["zip_sha256"],
        "raw_metadata_sha256": {n: sha(d) for n, d in metadata_bytes.items()},
        "ZIP_members_checked": len(inventory), "manifest_entries_checked": len(entries), "ZIP_CRCs_checked": True,
        "safe_unique_members_checked": True, "members": [inventory[n] for n in sorted(inventory)],
        "sources": source_rows, "runtime_pins": runtime, "commands": summaries,
        "completed_modules": MODULES[:completed_count], "command_count": len(commands),
        "successful_strict_compile_commands": sum(c["name"].endswith("-compile") and c["exit_code"] == 0 for c in commands),
        "successful_axiom_commands": sum(c["name"].endswith("-axioms") and c["exit_code"] == 0 for c in commands),
        "successful_kernel_commands": sum(c["name"].endswith("-kernel") and c["exit_code"] == 0 for c in commands),
        "public_axiom_reports_checked": len(axiom_inventory), "axioms": axiom_inventory,
        "independent_contract_source_sha256": CONTRACT_SHA,
        "independent_contracts": NAMES["E358A0bd.ExpectedTypes"], "all_four_contracts_replayed": success,
        "objects_hashed_from_original_ZIP": object_inventory, "native_objects_extracted": False,
        "terminal_failed_command": None if success else names[-1], "failed_diagnostics": failed_diagnostics,
        "registered_H2_proved": False, "stock_verdict": None, "local_Lean_execution": False,
        "boundary": "Offline authentication of actual hosted evidence only; no unrestricted collision bound or registered stock acceptance.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--packet", required=True, type=Path, help="artifact.zip plus metadata.json or raw run/jobs/artifacts JSON")
    parser.add_argument("--expected-head", required=True)
    parser.add_argument("--expected-run-id", required=True, type=int)
    parser.add_argument("--expected-job-id", required=True, type=int)
    parser.add_argument("--expected-artifact-id", required=True, type=int)
    parser.add_argument("--expected-attempt", type=int, default=1)
    parser.add_argument("--expected-zip-sha256", required=True)
    parser.add_argument("--expected-zip-bytes", required=True, type=int)
    parser.add_argument("--allow-failed-prefix", action="store_true")
    parser.add_argument("--output", type=Path, help="optional review JSON; omitted means stdout only")
    args = parser.parse_args()
    expected = {"head": args.expected_head, "run": args.expected_run_id, "job": args.expected_job_id,
                "artifact": args.expected_artifact_id, "attempt": args.expected_attempt,
                "zip_sha256": args.expected_zip_sha256, "zip_bytes": args.expected_zip_bytes}
    receipt = authenticate(args.repo, args.packet, expected, args.allow_failed_prefix)
    encoded = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    if args.output:
        need(not args.output.is_symlink() and args.output.parent.is_dir(), "safe existing output directory")
        if args.output.exists():
            need(args.output.read_text() == encoded, "existing review differs; select a new output path")
        else:
            args.output.write_text(encoded)
        print(json.dumps({k: receipt[k] for k in ["status", "source_commit", "run_id", "job_id", "artifact_id",
              "artifact_sha256", "ZIP_members_checked", "command_count", "public_axiom_reports_checked",
              "all_four_contracts_replayed", "registered_H2_proved", "stock_verdict"]}, indent=2))
    else:
        print(encoded, end="")


if __name__ == "__main__":
    need(__debug__, "optimized Python is not supported")
    main()
