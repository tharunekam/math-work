#!/usr/bin/env python3
"""Authenticate the complete original conditional Root stock artifact, read-only.

This replays no Lean/checker command and executes no archived program. It binds
the actual hosted metadata, immutable controls and source, unchanged official
checker inputs, all recorded commands/streams/resources, exact verdict, and the
complete ZIP inventory. It proves no child quadrant or upstream merge.
"""
import argparse
import os
import fcntl
import hashlib
import json
import math
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
REVIEW = HERE / "inputs"
HEAD = "a5048e09cfbc04271d7d4f4b91392da7940edabd"
SOURCE_FREEZE = "69758f65827b3de66a1ff645d89bbf7db4d6d4c1"
RUN, JOB, WORKFLOW_ID = 49263667370, 151563773253, 453366313
ARTIFACT_ID = ARCHIVE_BYTES = ARCHIVE_SHA = None
BASE = "verification/e107-reduced-9538/session-026b/publication/root-r2/"
WORKFLOW = ".github/workflows/e107-root-stock-fork-026b.yml"
BRANCH = "swarm/problem-Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2"
PINS = {'scope-review.json': 'b007729286e9c477b2ed88dd3a3e24aac37c275264a210029a2c2c51ab23a55c', 'request.json': 'c07f918e5605179b1403004798b85663a92aeaed35c96b00f4959e1e7f59c368', 'request.disabled.json': '4a88f573729e9e561a79e4a38edc8f6af6178b286fbd99b69a3c142bd116d7dc', 'check.py': 'fadeb6b2f0753ce8ca37763f3cc670247bc2bf4c30378a8087a28580814e7965', 'workflow.yml': '0fb1e363f1203971b8b113d99026003d387b483e8eca71e8050200212175b027', 'bootstrap-runtime.py': '79a99a96210a417ca1bc1d29d4265a260be8a82a5c34a02a9f34e777464374c6', 'official-check.sh': 'f0e09b69ba2119176527d5d8d6feb7a601aca0bd445693715dd8e1472cf4ea66', 'candidate-Root.lean': 'e1ad997a5e1c281e0af7dec198350da35de60b5804e46e5f74320f94f5e0a1f2', 'original-request.json': '40070ba8a43e8ffaa244ee7b7e649a3c633b02536c6feb2e216b9b45d7df769e', 'bound-control-review.json': '34515c9606fcf24819e268c7823938d0013e560995fcf0f3b479a6b1f997fe42', 'fork-parent-review.json': 'cbd3353f50164901c50dd1938e4a185c390c200b8822404431a48dc960e3db57', 'current-canonical-rebind.json': 'fc25fcb28b3826f303779734268f14cc65b6f6a6c34181ab503c36dbb30c1239', 'archive-core-paths.json': 'd6ccc0a44669c11f082052f4d0ed54a1b67c4e195407a6b5d5e4a65f1eebc998'}

CHECKS = []


def need(value, label):
    CHECKS.append({"check": label, "passed": bool(value)})
    if not value:
        raise ValueError(label)


def fp(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def fields(value):
    return {k: value[k] for k in ("bytes", "sha256", "git_blob")}


def parse(data):
    def pairs(items):
        value = {}
        for key, item in items:
            if key in value:
                raise ValueError("Duplicate JSON key: " + key)
            value[key] = item
        return value
    def bad(value):
        raise ValueError("Non-finite JSON value: " + value)
    return json.loads(data, object_pairs_hook=pairs, parse_constant=bad)


def git_read(repo, commit, path):
    need(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "Immutable Git commit identifier")
    result = subprocess.run(["git", "--no-replace-objects", "-C", str(repo), "show", commit + ":" + path],
                            capture_output=True, timeout=60, check=False,
                            env=dict(os.environ, GIT_NO_LAZY_FETCH="1"))
    need(result.returncode == 0 and result.stderr == b"", "Original immutable Git source: " + path)
    return result.stdout


def resources(raw, label):
    text = raw.decode()
    need(re.findall(r"(?m)^\s*Exit status: (\d+)\s*$", text) == ["0"]
         and "Command terminated" not in text and "Command exited with non-zero status" not in text,
         "Genuine GNU time successful exit: " + label)
    values = re.findall(r"(?m)^\s*Maximum resident set size \(kbytes\): (\d+)\s*$", text)
    need(len(values) == 1, "Genuine GNU time maximum RSS: " + label)
    return int(values[0]) * 1024


def bind_expected(args, report):
    """Bind only separately observed metadata; a pending document cannot authorize acceptance."""
    global ARTIFACT_ID, ARCHIVE_BYTES, ARCHIVE_SHA
    raw = args.expected_metadata.read_bytes()
    expected = parse(raw)
    need(set(expected) == {"schema", "observed_complete_success_metadata", "source_freeze_commit",
         "source_freeze_request_sha256", "activation_commit", "run_id", "job_id", "workflow_id",
         "run_attempt", "artifact_id", "archive_bytes", "archive_sha256", "observed_utc"},
         "Exact separately observed metadata schema")
    need(expected["schema"] == "e107-026b-observed-fork-stock-run-v1"
         and expected["observed_complete_success_metadata"] is True,
         "Actual complete successful metadata must have been observed; pending is refused")
    known = {"source_freeze_commit": SOURCE_FREEZE,
             "source_freeze_request_sha256": PINS["request.disabled.json"],
             "activation_commit": HEAD, "run_id": RUN, "job_id": JOB,
             "workflow_id": WORKFLOW_ID, "run_attempt": 1}
    need(all(expected[k] == v for k, v in known.items()), "Exact observed source freeze, activation and native run bindings")
    need(all(type(expected[k]) is int and expected[k] > 0 for k in
             ("run_id", "job_id", "workflow_id", "run_attempt", "artifact_id", "archive_bytes")),
         "Actual positive numeric run and artifact identifiers")
    need(expected["archive_bytes"] <= 512 * 1024 * 1024
         and isinstance(expected["archive_sha256"], str)
         and re.fullmatch(r"[0-9a-f]{64}", expected["archive_sha256"]) is not None,
         "Actual bounded artifact size and exact complete SHA256")
    need(isinstance(expected["observed_utc"], str)
         and re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:.]+(?:Z|\+00:00)", expected["observed_utc"]) is not None,
         "Actual observation timestamp is explicitly recorded in UTC")
    ARTIFACT_ID, ARCHIVE_BYTES, ARCHIVE_SHA = (
        expected["artifact_id"], expected["archive_bytes"], expected["archive_sha256"])
    report.update(expected_metadata=fp(raw), expected_observation=expected,
                  source_freeze_commit=SOURCE_FREEZE,
                  separate_fork_source_repository=str(args.source_repository))


def check_fork_bindings(args, baseline, report):
    """Add routing/provenance checks without replacing the original verifier gates."""
    request = parse(baseline["request.json"])
    original = parse(baseline["original-request.json"])
    need(request["source"]["repository"] == "tharunekam/open-math-agents"
         and request["source"]["commit"] == "aa3bd4f4085cc9a9f50e91672a4357655a1dd5d2"
         and request["upstream"]["commit"] == "f5696590b986f2ff6dedc72c8b3c08a62df20462"
         and request["source"]["path"] == request["candidate"]["path"],
         "Exact clean fork source repository, commit, path and original current-base snapshot")
    for key in ("runtime", "execution", "canonical"):
        need(request[key] == original[key], "Original proof/runtime/resource policy remains exact: " + key)
    need(request["upstream"]["trusted_files"] == original["upstream"]["trusted_files"]
         and request["upstream"]["tools_tree"] == original["upstream"]["tools_tree"],
         "All103 trusted input byte pins and whole tools tree remain original")
    candidate = dict(request["candidate"], source_path=original["candidate"]["source_path"])
    need(candidate == original["candidate"], "Original literal hypotheses, target, source identity and candidate contract are unchanged")
    need(request["session_id"] == "sess-20261214-0607-026b", "Exact current publishing session")
    freeze_request = git_read(args.repository, SOURCE_FREEZE, BASE + "request.json")
    need(freeze_request == baseline["request.disabled.json"], "Actual committed source freeze held the exact disabled request")
    need(freeze_request.replace(b'"enabled": false', b'"enabled": true', 1) == baseline["request.json"],
         "Actual activation changes only the reviewed enabled Boolean")
    for control in request["controls"]:
        need(fp(git_read(args.repository, SOURCE_FREEZE, control["path"])) == fields(control),
             "Every executable/control byte was already frozen before activation: " + control["path"])
    review = parse(baseline["bound-control-review.json"])
    need(review["complete"] is True and review["failed_checks"] == 0
         and review["status"] == "PASS_BOUND_STOCK_CONTROLS_PENDING_ACTUAL_REPLAY"
         and review["fork_commit"] == request["source"]["commit"]
         and review["upstream_commit"] == request["upstream"]["commit"],
         "Independent control-policy review binds this exact fork and base")
    fork = parse(baseline["fork-parent-review.json"])
    need(fork["complete"] is True and fork["status"] == "PASS_ACTUAL_FORK_SINGLE_PARENT_ONE_FILE_TREE_BINDING"
         and fork["fork_commit"] == request["source"]["commit"]
         and fork["single_parent"] == request["upstream"]["commit"]
         and fork["sole_changed_path"] == request["candidate"]["path"]
         and fork["source_bytes"] == request["source"]["bytes"]
         and fork["source_git_blob"] == request["source"]["git_blob"]
         and fork["source_sha256"] == request["source"]["sha256"],
         "Separate genuine API/native-tree review binds the one-file fork parent and source")
    current = parse(baseline["current-canonical-rebind.json"])
    need(current["complete"] is True and current["current_main"] == request["upstream"]["commit"]
         and current["current_file_sha256_independently_recomputed"] is False
         and current["all109_git_blob_identities_equal"] is True,
         "Earlier tree-only rebind remains explicitly separate from current full byte authentication")
    report.update(source_freeze_request=fp(freeze_request),
                  independent_control_review=fp(baseline["bound-control-review.json"]),
                  separate_fork_parent_review=fp(baseline["fork-parent-review.json"]),
                  original_stock_request=fp(baseline["original-request.json"]))


def expected_packet_paths(args, baseline, report):
    """The unchanged279 core members plus every actual committed control, with no exclusions."""
    core = parse(baseline["archive-core-paths.json"])
    need(core["schema"] == "e107-stock-fixed-core-inventory-v1"
         and core["original_full_authentication_sha256"] == "23578393d0d9d2fa470834dd866fa8300d8bbbc99bbeaf3265f5d44441285f03"
         and core["original_full_artifact_sha256"] == "d607df59cbb4fc0cdcf46264ffcb26ee56c16bc6d9231cc0bf97fd5aa286ad45"
         and core["original_archive_count"] == 296 and core["original_reviewed_controls_count"] == 17
         and len(core["paths"]) == len(set(core["paths"])) == 279
         and not any(x.startswith("reviewed-controls/") for x in core["paths"]),
         "Exact fixed core inventory derived from the completely authenticated original ZIP")
    argv = ["git", "--no-replace-objects", "-C", str(args.repository), "ls-tree", "-r", "-z",
            "--name-only", HEAD, "--", BASE]
    result = subprocess.run(argv, capture_output=True, timeout=60, check=False,
                            env=dict(os.environ, GIT_NO_LAZY_FETCH="1"))
    need(result.returncode == 0 and result.stderr == b"", "Read actual immutable reviewed-controls path inventory without fetching")
    paths = [x.decode() for x in result.stdout.split(b"\0") if x]
    need(paths and len(paths) == len(set(paths)) and all(x.startswith(BASE) for x in paths),
         "Complete unique exact-prefix control tree inventory")
    controls = {"reviewed-controls/" + x.removeprefix(BASE) for x in paths}
    need({"reviewed-controls/" + name for name in ("request.json", "check.py", "bootstrap-runtime.py", "emit-text-evidence.py", "workflow.yml")} <= controls,
         "All executing controls are present in the committed inventory")
    expected = set(core["paths"]) | controls
    need(len(expected) == 279 + len(controls), "Disjoint unchanged core and complete current committed controls")
    report.update(expected_archive_core_members=279, expected_committed_control_members=len(controls),
                  expected_complete_archive_members=len(expected),
                  committed_control_paths=paths, committed_control_inventory_stdout=fp(result.stdout))
    return expected


def actual_archive_path(args, report):
    """An optional sealed memfd is only a path adapter; all original ZIP checks remain unchanged."""
    if args.archive_fd is None:
        report["archive_input_mode"] = "local_path"
        return args.archive if args.archive is not None else args.run_directory / "full.zip"
    need(args.archive_fd >= 3, "Archive descriptor is distinct from standard streams")
    need(sys.platform.startswith("linux"), "Sealed descriptor adapter requires the reviewed Linux API")
    needed = (getattr(fcntl, "F_SEAL_SEAL", 0x0001)
              | getattr(fcntl, "F_SEAL_SHRINK", 0x0002)
              | getattr(fcntl, "F_SEAL_GROW", 0x0004)
              | getattr(fcntl, "F_SEAL_WRITE", 0x0008))
    actual = fcntl.fcntl(args.archive_fd, getattr(fcntl, "F_GET_SEALS", 1034))
    descriptor = os.fstat(args.archive_fd)
    need(actual & needed == needed and stat.S_ISREG(descriptor.st_mode)
         and descriptor.st_size == ARCHIVE_BYTES,
         "Memory-backed archive is sealed against writes and resizing at the actual complete size")
    report["archive_input_mode"] = "sealed_memfd_path"
    report["archive_memfd_seals"] = actual
    return Path("/proc/self/fd/" + str(args.archive_fd))


def authenticate(args, report):
    baseline = {}
    for name, digest in PINS.items():
        raw = (REVIEW / name).read_bytes()
        need(fp(raw)["sha256"] == digest, "Independent reviewed input: " + name)
        baseline[name] = raw
    check_fork_bindings(args, baseline, report)
    scope, request = parse(baseline["scope-review.json"]), parse(baseline["request.json"])
    need(scope["complete"] is True and scope["acceptance_observed"] is False,
         "Static scope review is preserved without inventing its original acceptance")
    metadata = {name: (args.run_directory / name).read_bytes() for name in ("run.json", "jobs.json", "artifacts.json")}
    run, jobs, artifacts = [parse(metadata[name]) for name in ("run.json", "jobs.json", "artifacts.json")]
    need(run["id"] == RUN and run["head_sha"] == HEAD and run["workflow_id"] == WORKFLOW_ID
         and run["run_attempt"] == 1 and run["path"] == WORKFLOW and run["head_branch"] == BRANCH
         and run["repository"]["full_name"] == "tharunekam/math-work"
         and run["status"] == "completed" and run["conclusion"] == "success", "Exact successful official-stock run")
    need(jobs["total_count"] == len(jobs["jobs"]) == 1, "Complete single stock job inventory")
    job = jobs["jobs"][0]
    need(job["id"] == JOB and job["run_id"] == RUN and job["run_attempt"] == 1
         and job["head_sha"] == HEAD and job["name"] == "root-stock"
         and job["status"] == "completed" and job["conclusion"] == "success", "Exact actual successful stock job")
    steps = {step["name"]: step for step in job["steps"]}
    need(len(steps) == len(job["steps"]), "Unique actual job steps")
    for name in ("Read the exact executing controls", "Authenticate the candidate before runtime setup",
                 "Execute the unchanged standard runtime bootstrap", "Check the sole Root candidate with the unchanged official checker",
                 "Preserve every genuine partial result and index the complete evidence", "Retain the complete original stock evidence"):
        need(steps[name]["status"] == "completed" and steps[name]["conclusion"] == "success", "Actual completed stock workflow step: " + name)
    need(artifacts["total_count"] == len(artifacts["artifacts"]) == 2, "Complete actual full/text artifact inventory")
    matches = [a for a in artifacts["artifacts"] if a["id"] == ARTIFACT_ID]
    need(len(matches) == 1, "Unique original full stock artifact")
    artifact = matches[0]
    need(artifact["name"] == f"e107-root-stock-full-fork-026b-{RUN}-1" and artifact["size_in_bytes"] == ARCHIVE_BYTES
         and artifact["digest"] == "sha256:" + ARCHIVE_SHA and artifact["expired"] is False
         and artifact["workflow_run"]["id"] == RUN and artifact["workflow_run"]["head_sha"] == HEAD,
         "Original full stock archive API identity")
    archive_path = actual_archive_path(args, report)
    archive_raw = archive_path.read_bytes()
    need(len(archive_raw) == ARCHIVE_BYTES and fp(archive_raw)["sha256"] == ARCHIVE_SHA, "Every original archive byte matches GitHub digest")
    packet, inventory = {}, []
    expected_names = expected_packet_paths(args, baseline, report)
    with zipfile.ZipFile(archive_path) as archive:
        infos = archive.infolist()
        names = [i.filename for i in infos]
        need(len(names) == len(set(names)) == len(expected_names) and set(names) == expected_names,
             "Exact unique complete ZIP: original279 core members plus every actual committed control")
        need(sum(i.file_size for i in infos) <= 512 * 1024 * 1024, "Bounded full stock payload")
        for info in infos:
            name, p = info.filename, PurePosixPath(info.filename)
            need(name and not p.is_absolute() and ".." not in p.parts and "\\" not in name and "\0" not in name
                 and str(p) == name and info.orig_filename == name and not info.is_dir()
                 and not stat.S_ISLNK(info.external_attr >> 16) and not (info.flag_bits & 1)
                 and info.compress_type in (0, 8) and info.file_size <= 128 * 1024 * 1024, "Safe original member: " + name)
            raw = archive.read(info)
            need(len(raw) == info.file_size, "Complete original payload and CRC: " + name)
            packet[name] = raw
            inventory.append({"path": name, "crc32": f"{info.CRC:08x}", **fp(raw)})
    report.update(archive={"id": ARTIFACT_ID, "members": len(packet), **fp(archive_raw)},
                  actual_metadata={k: fp(v) for k, v in metadata.items()}, payload_inventory=inventory)
    index = parse(packet["file-index.json"])
    indexed = {row["path"]: row for row in index}
    need(len(indexed) == len(index) and set(indexed) == set(packet) - {"file-index.json"}, "Complete file-index closure without exclusions")
    for name, spec in indexed.items():
        actual = fp(packet[name])
        need(actual["bytes"] == spec["bytes"] and actual["sha256"] == spec["sha256"], "Indexed original bytes: " + name)
    gh = {"GITHUB_REPOSITORY": "tharunekam/math-work", "GITHUB_RUN_ID": str(RUN), "GITHUB_RUN_ATTEMPT": "1",
          "GITHUB_SHA": HEAD, "GITHUB_WORKFLOW_SHA": HEAD,
          "GITHUB_WORKFLOW_REF": "tharunekam/math-work/" + WORKFLOW + "@refs/heads/" + BRANCH}
    need(parse(packet["context/run.json"]) == gh, "Actual archived executing workflow context")
    for name in [n for n in packet if n.startswith("reviewed-controls/")]:
        need(packet[name] == git_read(args.repository, HEAD, BASE + name.removeprefix("reviewed-controls/")),
             "Every archived control equals the actual committed control: " + name)
    need(packet["reviewed-controls/request.json"] == baseline["request.json"]
         and packet["reviewed-controls/check.py"] == baseline["check.py"]
         and packet["reviewed-controls/bootstrap-runtime.py"] == baseline["bootstrap-runtime.py"], "Exact independently reviewed active controls")
    need(packet["reviewed-controls/workflow.yml"] == packet["context/executed-workflow.yml"] == baseline["workflow.yml"]
         == git_read(args.repository, HEAD, WORKFLOW), "Exact actual installed workflow")
    for control in request["controls"]:
        name = PurePosixPath(control["path"]).name
        need(fp(packet["reviewed-controls/" + name]) == fields(control)
             and packet["stock-result/provenance/" + name] == packet["reviewed-controls/" + name], "Exact stock provenance control: " + name)
    need(packet["stock-result/provenance/request.json"] == baseline["request.json"]
         and packet["stock-result/provenance/executed-workflow.yml"] == baseline["workflow.yml"], "Exact request/workflow stock provenance")
    result_raw, verdict_raw = packet["stock-result/result.json"], packet["stock-result/stock/verdict.json"]
    result, verdict = parse(result_raw), parse(verdict_raw)
    need(result["schema"] == "e107-root-official-stock-result-v1" and result["session_id"] == "sess-20261214-0607-026b"
         and result["complete"] is True and result["stock_accepted"] is True and result["failure"] is None
         and result["independently_authenticated"] is False and result["github"] == gh, "Actual completed source-bound official stock receipt")
    need(result["reviewed_request"] == fp(baseline["request.json"]) and result["workflow"] == fp(baseline["workflow.yml"]), "Result binds original reviewed controls")
    source, candidate = request["source"], request["candidate"]
    source_raw = git_read(args.source_repository, source["commit"], source["path"])
    candidate_name = "stock-result/candidate/" + candidate["path"]
    need(source_raw == baseline["candidate-Root.lean"] == packet[candidate_name]
         and fp(source_raw) == fields(source) == fields(candidate) and len(source_raw) == 322143 <= 524288,
         "Exact unchanged original Root source and unchanged upstream file cap")
    need(result["candidate"] == dict(fields(source), upstream_path=candidate["path"], source_commit=source["commit"], source_path=source["path"]),
         "Result binds exact original source path, commit and submission path")
    text = source_raw.decode()
    need(re.findall(r"^import ([^\s]+)\s*$", text, re.M) == candidate["imports"], "Original direct canonical import preserved")
    for i, hypothesis in enumerate(candidate["hypotheses"], 1):
        need(re.findall(r"(?m)^def H" + str(i) + r" : Prop := (.+)$", text) == [hypothesis], "Exact original literal hypothesis H" + str(i))
    need(candidate["hypothesis_count"] == len(candidate["hypotheses"]) == 4
         and re.search(r"theorem main : H1 → H2 → H3 → H4 →\s*" + re.escape(candidate["expected"]["target"]) + r"\s*:=", text),
         "Exact four-hypothesis conditional Root theorem target")
    all_inputs = request["upstream"]["trusted_files"] + request["canonical"]
    need(len(request["upstream"]["trusted_files"]) == 103 and len(request["canonical"]) == 6
         and len({row["path"] for row in all_inputs}) == 109, "Exactly 103 trusted inputs and six canonical ancestors")
    expected_inputs = {row["path"]: fields(row) for row in all_inputs}
    need(result["inputs_before"] == result["inputs_after"] == expected_inputs, "All 109 trusted inputs unchanged before and after")
    need({n.removeprefix("stock-result/inputs/upstream/") for n in packet if n.startswith("stock-result/inputs/upstream/")}
         == set(expected_inputs), "Complete original official-input snapshot")
    for name, identity in expected_inputs.items():
        need(fp(packet["stock-result/inputs/upstream/" + name]) == identity, "Exact unchanged official input bytes: " + name)
    need(packet["stock-result/inputs/upstream/tools/check.sh"] == baseline["official-check.sh"], "Unmodified official checker bytes")
    runtime = request["runtime"]
    setup_raw = packet["runtime-setup/receipt.json"]
    setup = parse(setup_raw)
    need(setup["schema"] == "e107-runtime-bootstrap-receipt-v1" and setup["complete"] is True and setup["executed"] is True
         and setup["failure"] is None and setup["official_archive_digest_verified"] is True
         and setup["original_formal_module_built"] is True and setup["independently_authenticated"] is False
         and setup["runtime_object_forest_independently_replayed"] is False
         and setup["boundary"] == "TRUSTED_STANDARD_RUNTIME", "Actual successful pinned standard runtime bootstrap")
    need(setup["github"] == {k: gh[k] for k in ("GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA")}
         and setup["runtime"] == runtime and setup["recipe"] == fields(request["runtime_setup"]["recipe"])
         and setup["reviewed_request"] == fp(baseline["request.json"]), "Same-run runtime, recipe and request bindings")
    need(setup["archive"]["sha256"] == setup["lean_archive_sha256"] == runtime["lean_archive_sha256"]
         and packet["stock-result/runtime/bootstrap-receipt.json"] == setup_raw and result["bootstrap_receipt"] == fp(setup_raw),
         "Actual official archive hash and preserved setup receipt")
    runner = "/home/runner/work/math-work/math-work"
    formal = runner + "/formal"
    runtime_home = "/home/runner/work/_temp/root-stock-standard-runtime"
    lean_bin = runtime_home + "/lean-4.33.1-linux/bin"
    need(setup["lean_bin"] == lean_bin and setup["base_build_target"] == "+FormalConjectures.ErdosProblems.«107»"
         and setup["base_module"] == "FormalConjectures.ErdosProblems.«107»", "Exact official runtime and original Formal module")
    before = {name: packet["stock-result/runtime/before/" + name] for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")}
    after = {name: packet["stock-result/runtime/after/" + name] for name in before}
    need(before["lake-manifest.json"] == after["lake-manifest.json"]
         and fp(before["lake-manifest.json"])["sha256"] == runtime["lake_manifest_sha256"]
         and before["lean-toolchain"] == after["lean-toolchain"] == b"leanprover/lean4:v4.33.1\n", "Exact unchanged dependency lock and Lean toolchain")
    addition = b'\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n'
    need(after["lakefile.toml"] == before["lakefile.toml"] + addition, "Only official generated ancestor-library stanza added to lakefile")
    version = result["runtime"]["observed_version"]
    need(result["runtime"] == dict(runtime, observed_version=version)
         and version == "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit " + runtime["lean_commit"] + ", Release)", "Exact observed Lean version and compiler commit")
    archive_location = runtime_home + "/lean-4.33.1-linux.tar.zst"
    setup_specs = [
        ("formal-head", ["git", "rev-parse", "HEAD"], formal, 1800, runtime["commit"]),
        ("official-lean-download", ["curl", "--fail", "--silent", "--show-error", "--location", "--retry", "3", "--output", archive_location,
          "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"], runtime_home, 1200, None),
        ("official-lean-extract", ["tar", "--zstd", "-xf", archive_location], runtime_home, 1200, None),
        ("lean-version", [lean_bin + "/lean", "--version"], formal, 1800, version),
        ("pinned-mathlib-cache", [lean_bin + "/lake", "exe", "cache", "get"], formal, 1800, None)]
    for package in parse(before["lake-manifest.json"])["packages"]:
        cwd = formal + "/.lake/packages/" + package["name"]
        setup_specs += [("package-" + package["name"] + "-head", ["git", "rev-parse", "HEAD"], cwd, 1800, package["rev"]),
                        ("package-" + package["name"] + "-clean", ["git", "diff", "--name-only", "HEAD", "--"], cwd, 1800, "")]
    setup_specs += [("formal-erdos107-base", [lean_bin + "/lake", "build", setup["base_build_target"]], formal, 1800, None),
                    ("formal-clean", ["git", "diff", "--name-only", "HEAD", "--"], formal, 1800, "")]
    need(len(setup["commands"]) == len(setup_specs) == 25, "Complete exact 25-command actual bootstrap")
    for record, (label, argv, cwd, timeout, stdout) in zip(setup["commands"], setup_specs):
        need(record["label"] == label and record["argv"] == argv and record["cwd"] == cwd
             and record["executed_argv"] == ["timeout", "--kill-after=30s", str(timeout) + "s", *argv]
             and record["completed"] is True and record["exit_code"] == 0
             and math.isfinite(record["seconds"]) and record["seconds"] >= 0, "Exact actual successful bootstrap command: " + label)
        for kind in ("stdout", "stderr"):
            need(record[kind]["path"] == "_run/runtime-setup/raw/" + label + "." + kind
                 and fp(packet["runtime-setup/raw/" + label + "." + kind]) == fields(record[kind]), "Actual bootstrap raw stream: " + label + "/" + kind)
        if stdout is not None:
            need(packet["runtime-setup/raw/" + label + ".stdout"].decode().strip() == stdout, "Original runtime version/revision/clean output: " + label)
    heads = {"controls": HEAD, "sources": source["commit"], "upstream": request["upstream"]["commit"], "formal": runtime["commit"]}
    need(result["checkouts"] == heads, "Exact four immutable checkouts")
    specs = []
    for name, head in heads.items():
        specs += [(name + "-head", ["git", "rev-parse", "HEAD"], runner + "/" + name, 60, (head + "\n").encode()),
                  (name + "-tracked-clean", ["git", "diff", "--name-only", "HEAD", "--"], runner + "/" + name, 60, b"")]
    specs.append(("request-committed", ["git", "show", "HEAD:" + BASE + "request.json"], runner + "/controls", 60, baseline["request.json"]))
    for row in request["controls"]:
        name = PurePosixPath(row["path"]).name
        specs.append(("control-" + name.replace(".", "-"), ["git", "show", "HEAD:" + row["path"]], runner + "/controls", 60, packet["reviewed-controls/" + name]))
    specs += [("workflow-committed", ["git", "show", "HEAD:" + WORKFLOW], runner + "/controls", 60, baseline["workflow.yml"]),
              ("upstream-tools-tree", ["git", "rev-parse", "HEAD:tools"], runner + "/upstream", 60, (request["upstream"]["tools_tree"] + "\n").encode()),
              ("source-committed", ["git", "show", "HEAD:" + source["path"]], runner + "/sources", 60, source_raw),
              ("candidate-tree-absence", ["git", "ls-tree", "HEAD", "--", candidate["path"]], runner + "/upstream", 60, b""),
              ("upstream-untracked-before", ["git", "ls-files", "--others", "--exclude-standard"], runner + "/upstream", 60, b""),
              ("lean-version", [lean_bin + "/lean", "--version"], formal, 60, (version + "\n").encode()),
              ("stock-root", ["bash", "tools/check.sh", candidate["path"], "/home/runner/work/_temp/root-stock-bundle/stock-result/stock/verdict.json"], runner + "/upstream", 3600, b""),
              ("upstream-tracked-after", ["git", "diff", "--name-only", "HEAD", "--"], runner + "/upstream", 60, b""),
              ("upstream-untracked-after", ["git", "ls-files", "--others", "--exclude-standard"], runner + "/upstream", 60, (candidate["path"] + "\n").encode())]
    need(len(specs) == len(result["commands"]) == 22, "Complete ordered 22-command stock driver receipt")
    maxima = []
    stock_record = None
    for record, (label, argv, cwd, timeout, stdout) in zip(result["commands"], specs):
        resource_path = "/home/runner/work/_temp/root-stock-bundle/stock-result/raw/" + label + ".resources"
        executed = ["/usr/bin/time", "-v", "-o", resource_path, "timeout", "--kill-after=30s", str(timeout) + "s", *argv]
        need(record["label"] == label and record["argv"] == argv and record["executed_argv"] == executed
             and record["cwd"] == cwd and record["completed"] is True and record["exit_code"] == 0
             and record["timeout_seconds"] == timeout and record["kill_grace_seconds"] == 30
             and math.isfinite(record["seconds"]) and record["seconds"] >= 0, "Actual exact successful stock-stage command: " + label)
        need(parse(packet["stock-result/raw/" + label + ".json"]) == record, "Actual raw command record equality: " + label)
        for kind in ("stdout", "stderr", "resources"):
            need(record[kind]["path"] == "raw/" + label + "." + kind
                 and fp(packet["stock-result/raw/" + label + "." + kind]) == fields(record[kind]), "Exact actual command raw payload: " + label + "/" + kind)
        need(packet["stock-result/raw/" + label + ".stdout"] == stdout, "Exact actual immutable command output: " + label)
        maxima.append(resources(packet["stock-result/raw/" + label + ".resources"], label))
        if label == "stock-root":
            stock_record = record
        else:
            need(packet["stock-result/raw/" + label + ".stderr"] == b"", "Clean metadata command stderr: " + label)
    need(result["stock_environment"] == {"OMA_FC": formal, "OMA_NO_LOCAL_CHECKS": None}, "No disabled local checker setting")
    need(result["verdict"] == verdict and result["verdict_identity"] == fp(verdict_raw), "Exact original official verdict bytes")
    need(verdict["ok"] is True and verdict["errors"] == [] and verdict["file"] == candidate["path"]
         and verdict["hypotheses"] == candidate["hypotheses"] and len(verdict["hypotheses"]) == 4, "Original accepted exact source and four literal hypotheses")
    for key, value in candidate["expected"].items():
        need(verdict[key] == value, "Exact official conditional Root verdict field: " + key)
    log = verdict["log"]
    markers = re.findall(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", log)
    need(len(markers) == 1 and log.count("OMA guard: ok") == 1 and log.index("OMA guard: ok") < log.index(markers[0]),
         "Unique genuine official statement guard and audit nonce")
    pattern = r"'" + re.escape(candidate["expected"]["theorem"]) + r"'\s+depends on axioms:\s*\[([^\]]*)\]"
    named = list(re.finditer(pattern, log))
    need(len(named) == 1 and named[0].start() > log.index(markers[0]), "Final exact named theorem axiom report after nonce")
    axioms = [a.strip() for a in named[0].group(1).split(",") if a.strip()]
    need(axioms == result["axioms"] == ["propext", "Classical.choice", "Quot.sound"], "Exactly the three standard axioms")
    warnings = [line for line in log.splitlines() if "warning:" in line]
    need(len(warnings) == 1 and re.fullmatch(r"OMASubmission_[0-9]+\.lean:3:0: warning: " + re.escape('This file has more than one module docstring (`/-! ... -/`). Only the first one is treated as module documentation; convert additional ones to regular comments (`/- ... -/`).'), warnings[0]) is not None,
         "Preserve the actual nonfatal original module-docstring warning")
    stderr = packet["stock-result/raw/stock-root.stderr"].decode()
    need(re.fullmatch(r"check times: lint=[0-9.]+ prepare=[0-9.]+ stage=[0-9.]+ build=[0-9.]+ lean=[0-9.]+ audit=[0-9.]+ total=[0-9.]+\n", stderr) is not None,
         "Preserve nonempty original stock timing stderr")
    expected_driver = "".join(r["label"] + " 0\n" for r in result["commands"])
    expected_driver += json.dumps({"complete": True, "failure": None, "stock_accepted": True}, sort_keys=True) + "\n"
    need(packet["driver.stdout"].decode() == expected_driver and packet["driver.stderr"] == b"", "Actual outer driver stdout and stderr")
    need(parse(packet["bootstrap.stdout"]) == {"complete": True, "failure": None,
         "report": "/home/runner/work/_temp/root-stock-runtime-evidence/_run/runtime-setup/receipt.json"}
         and packet["bootstrap.stderr"] == b"", "Actual outer bootstrap stdout and stderr")
    resources(packet["driver.resources"], "outer driver")
    resources(packet["bootstrap.resources"], "outer bootstrap")
    need(not any(".olean" in name for name in packet), "No native-object authentication is inferred from this source/log stock bundle")
    report.update(complete=True, status="AUTHENTICATED_CLEAN_FORK_CONDITIONAL_ROOT_STOCK_ACCEPTANCE",
        clean_fork_replay_authenticated=True,
        conditional_root_stock_accepted=True, source=source, submission=candidate, original_verdict=verdict,
        verdict_identity=fp(verdict_raw), stock_result_identity=fp(result_raw), runtime=result["runtime"],
        upstream=request["upstream"]["commit"], upstream_tools_tree=request["upstream"]["tools_tree"],
        official_checker=fp(baseline["official-check.sh"]), trusted_inputs=109, canonical_ancestors=6,
        stock_driver_commands=22, bootstrap_commands=25, stock_command=stock_record,
        maximum_recorded_driver_command_rss_bytes=max(maxima), axioms=axioms,
        nonfatal_warnings=warnings, stock_timing_stderr=stderr, zero_warning_claim=False,
        original_author="sess-20261214-0409-8f15", stock_owner="sess-20261214-0607-026b",
        source_and_author_annotations_preserved=True,
        boundaries=["Only the unchanged conditional Root R2 reduction with its four original hypotheses is stock-accepted.",
          "No child quadrant proof, unconditional registered H2 proof, full native artifact, upstream PR or merge is authenticated by this result.",
          "All original stock artifact bytes were read, hashed and CRC-checked; this bundle contains no native object payloads.",
          "The pinned standard runtime archive/executables are bound by the original source-checked hosted receipts, not included and freshly replayed here.",
          "The original nonfatal module-docstring warning and nonempty timing stderr are preserved."])
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-directory", required=True, type=Path)
    parser.add_argument("--repository", required=True, type=Path)
    parser.add_argument("--source-repository", required=True, type=Path)
    parser.add_argument("--expected-metadata", required=True, type=Path)
    archive_group = parser.add_mutually_exclusive_group()
    archive_group.add_argument("--archive", type=Path)
    archive_group.add_argument("--archive-fd", type=int)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    if args.output.exists():
        parser.error("Refusing to overwrite an existing authentication result")
    report = {"schema": "e107-026b-clean-fork-official-stock-authentication-v1", "session": "sess-20261214-0607-026b",
        "complete": False, "status": "REJECTED_OR_INCOMPLETE", "conditional_root_stock_accepted": False,
        "run_id": RUN, "job_id": JOB, "head_sha": HEAD, "workflow_id": WORKFLOW_ID,
        "new_lean_execution": False, "archived_code_execution": False, "remote_mutation": False,
        "quadrant_completion_inferred": False, "upstream_merge_inferred": False,
        "full_native_artifact_authentication_inferred": False, "failure": None,
        "reproducer": fp(Path(__file__).read_bytes()), "argv": sys.argv}
    try:
        bind_expected(args, report)
        code = authenticate(args, report)
    except Exception as error:
        code = 1
        report["failure"] = type(error).__name__ + ": " + str(error)
    report.update(exit_code=code, checks=len(CHECKS), failed_checks=sum(not row["passed"] for row in CHECKS), checks_log=CHECKS)
    with args.output.open("x", encoding="utf-8") as stream:
        json.dump(report, stream, indent=2, sort_keys=True)
        stream.write("\n")
    print(json.dumps({k: report[k] for k in ("complete", "status", "checks", "failed_checks", "failure", "exit_code")}, sort_keys=True))
    return code


if __name__ == "__main__":
    raise SystemExit(main())
