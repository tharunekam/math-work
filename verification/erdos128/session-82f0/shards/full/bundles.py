#!/usr/bin/env python3
"""Source-bound bundles for the exact full E128 D1 modular proof.

This does not compile Lean or confer a mathematical result.  It authenticates
the exact successful output of the unchanged support runner and transports only
the explicitly requested objects.  The full schema requires the exact 1,694-leaf coverage and independently
reviewed deterministic source materialization. A shard alone is conditional.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
HARNESS = HERE.parent.parent / "harness"
SOURCE_DIR = HERE.parent.parent / "full-source"
sys.path.insert(0, str(HARNESS))
from common import binding, require_binding, write_json

NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
RESERVED = {"E128Expected82f0", "E128AxiomAudit82f0"}
ORIGINAL = {"Interpolation", "W160Mask", "SupportLift", "VegaDonors"}
BIND_KEYS = ("bytes", "sha256", "git_blob")
DIAGNOSTIC = re.compile(rb"\b(?:error|warning):|sorryAx|declaration uses .sorry.")


def fail(message):
    raise ValueError(message)


def require(condition, message):
    if not condition:
        fail(message)


def byte_binding(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def bound(value):
    return {key: value[key] for key in BIND_KEYS}


def read_json(path):
    return json.loads(Path(path).read_bytes())


def safe_path(value):
    require(isinstance(value, str) and value and "\\" not in value and ":" not in value,
            "Invalid relative path")
    p = PurePosixPath(value)
    require(not p.is_absolute() and all(x not in ("", ".", "..") for x in value.split("/")),
            "Non-canonical or escaping path")
    return p


def file_at(root, value):
    root = Path(root).resolve()
    p = safe_path(value)
    dest = root.joinpath(*p.parts)
    current = root
    for part in p.parts:
        current = current / part
        require(not current.is_symlink(), "Symlink in evidence or object path")
    require(dest.is_file() and dest.resolve().is_relative_to(root), "Missing or escaping file")
    return dest


def all_files(root):
    root = Path(root).resolve()
    found = []
    for p in sorted(root.rglob("*")):
        require(not p.is_symlink(), "Symlink in artifact")
        if p.is_file():
            found.append(p.relative_to(root).as_posix())
        else:
            require(p.is_dir(), "Special file in artifact")
    return found


def empty_directory(path):
    p = Path(path).resolve()
    p.mkdir(parents=True, exist_ok=True)
    require(not any(p.iterdir()), "Output directory must be empty")
    return p


def module_name(name, *, exported=False):
    require(isinstance(name, str) and NAME.fullmatch(name), "Invalid module name")
    if exported:
        require(name not in RESERVED, "Reserved contract/audit object cannot be exported")
        require(name.startswith("E128Session82f0.") or name in ORIGINAL,
                "Object is outside the explicit support namespace")
    return name


def module_path(name, suffix=".olean"):
    return module_name(name).replace(".", "/") + suffix


def github_identity():
    result = {"run_id": os.environ.get("GITHUB_RUN_ID", ""),
              "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT", ""),
              "control_commit": os.environ.get("GITHUB_SHA", ""),
              "workspace": os.environ.get("GITHUB_WORKSPACE", "")}
    require(re.fullmatch(r"[0-9]+", result["run_id"]), "Missing GitHub run identity")
    require(re.fullmatch(r"[0-9]+", result["run_attempt"]), "Missing GitHub attempt identity")
    require(re.fullmatch(r"[a-f0-9]{40}", result["control_commit"]), "Missing control commit")
    require(Path(result["workspace"]).is_absolute() and "\n" not in result["workspace"] and
            str(Path(result["workspace"]).resolve()) == result["workspace"], "Invalid GitHub workspace")
    return result


def validate_plan(plan):
    require(plan.get("schema_version") == 1 and plan.get("kind") == "E128_FULL_D1_SHARDS",
            "Only the exact full D1 modular plan is enabled")
    require(plan.get("registered_stock_verdict") is None and plan.get("whole_domain_binding") is True,
            "Full plan must retain its intended donor scope and separate stock status")
    materialization = plan["source_materialization"]
    for key, filename in (("request", "request.json"), ("materializer", "materialize.py"), ("commit_payload", "commit-payload.txt")):
        entry = materialization[key]
        require(entry["path"] == "verification/erdos128/session-82f0/full-source/" + filename,
                "Materialization control path changed")
        require(bound(entry) == binding(SOURCE_DIR / filename), "Frozen materialization control binding changed")
    source_request = read_json(SOURCE_DIR / "request.json")
    require(plan["source_commit"] == source_request["derived_commit"] and
            plan["source_tree"] == source_request["derived_tree"] and
            plan["source_base_commit"] == source_request["base_commit"], "Derived source identity differs from materialization")
    require(plan["pins"] == binding(HARNESS / "pins.json"), "Unchanged environment pins required")
    common = ["Interpolation", "W160Mask", "SupportLift", "VegaDonors",
              "E128Session82f0.CompactSelection", "E128Session82f0.Compact.Algebra",
              "E128Session82f0.Compact.Capacity", "E128Session82f0.Compact.Half",
              "E128Session82f0.Compact.Certificate", "E128Session82f0.Compact.Tree",
              "E128Session82f0.Compact.Domain", "E128Session82f0.FullExplicit.Support",
              "E128Session82f0.FullExplicit.Assemble"]
    require(plan["common_modules"] == common, "Exact accepted foundation module order changed")
    shards = plan.get("shards", [])
    require([s.get("id") for s in shards] == [f"s{i:02d}" for i in range(16)], "Expected exactly16 fixed shard IDs")
    expected_cells = [f"baseline:{i}" for i in range(1694)]
    require(plan.get("expected_cell_ids") == expected_cells, "Full leaf coverage declaration changed")
    seen = []
    for shard in shards:
        ids = shard["cell_ids"]
        require(len(ids) in (105, 106) and len(set(ids)) == len(ids), "Wrong shard size or duplicate leaf")
        require(all(re.fullmatch(r"baseline:[0-9]+", x) for x in ids), "Invalid full leaf identity")
        numbers = [int(x.split(":")[1]) for x in ids]
        require(numbers == sorted(numbers) and all(0 <= x < 1694 for x in numbers), "Invalid leaf order or range")
        require(ids == [f"baseline:{x}" for x in numbers], "Noncanonical leaf identity")
        seen.extend(numbers)
        safe_path(shard["request"]["path"])
        expected_exports = common + [f"E128Session82f0.FullExplicit.Baseline.Cell{x:04d}" for x in numbers]
        require(shard["exports"] == expected_exports, "Shard exports differ from its exact foundations and assigned leaves")
    require(sorted(seen) == list(range(1694)), "Missing or duplicated full leaf assignment")
    imported = plan["assembly"]["imported_modules"]
    union = sorted(set(x for s in shards for x in s["exports"]))
    require(imported == union and len(imported) == 1707, "Final imports differ from exact complete shard union")
    expected_new = ["E128Session82f0.FullTransfer"]
    expected_new += [f"E128Session82f0.FullExplicit.Baseline.Branches.Group{i:03d}" for i in range(55)]
    expected_new += ["E128Session82f0.FullExplicit.Baseline.Assembly", "E128Session82f0.FullExplicit.Baseline.Result"]
    require(plan["assembly"]["new_modules"] == expected_new, "Full branch/root/result compile closure changed")
    safe_path(plan["assembly"]["request"]["path"])
    return plan


def shard_spec(plan, shard_id):
    matches = [s for s in plan["shards"] if s["id"] == shard_id]
    require(len(matches) == 1, "Unexpected shard identifier")
    return matches[0]


def validate_request(plan, spec, request, *, assembly=False):
    require(request.get("schema_version") == 1 and request.get("kind") == "E128_DONOR_SUPPORT",
            "Wrong immutable support request")
    require(request["source_commit"] == plan["source_commit"], "Request source commit differs from plan")
    require(request["pins"] == plan["pins"], "Request runtime pin mismatch")
    names = [m["module"] for m in request["modules"]]
    require(len(names) == len(set(names)), "Duplicate request module")
    for name in names:
        module_name(name, exported=True)
    if assembly:
        require(names == plan["assembly"]["new_modules"], "Final source order differs from complete branch/root/result closure")
        require(not set(names) & set(plan["assembly"]["imported_modules"]), "Assembly shadows an imported object")
    else:
        require(names == spec["exports"], "Export list must equal every source module in the request")
    require(request["contract"]["module"] == "E128Expected82f0", "Wrong independent guard namespace")
    require(names or assembly, "A source-complete shard cannot be empty")
    require(request["theorems"] and len(request["theorems"]) == len(set(request["theorems"])),
            "Missing or duplicate named axiom targets")
    for name in request["theorems"]:
        module_name(name)
    require("E128Expected82f0.exact_type" not in request["theorems"], "Guard audit is appended independently")
    for timeout in ("compile_timeout_seconds", "kernel_timeout_seconds"):
        require(1 <= request.get(timeout, 1800) <= 1800, "Full support timeout exceeds the unchanged 1800-second bound")
    for entry in request["modules"] + request.get("data", []):
        safe_path(entry["path"])
        require(entry["path"].startswith(("lemmas/E128Session82f0/", "verification/erdos128/session-82f0/")),
                "Source is outside the owned packet")
    require(byte_binding(request["contract"]["content"].encode()) == bound(request["contract"]),
            "Literal guard binding mismatch")
    return names


def runtime_identity(runtime):
    pins = read_json(HARNESS / "pins.json")
    require(runtime.get("status") == "prepared" and runtime["pins"] == binding(HARNESS / "pins.json"),
            "Runtime was not prepared with the exact pins")
    require(runtime["package_revisions"] == pins["packages"], "Package revision mismatch")
    require(pins["compiler_commit"] in runtime["compiler_version"] and "4.33.1" in runtime["compiler_version"],
            "Compiler identity mismatch")
    return {k: runtime[k] for k in ("pins", "package_revisions", "compiler_version", "binaries", "mathlib_root_object")}


def check_axioms(raw, names, expected):
    require(not DIAGNOSTIC.search(raw), "Forbidden named-axiom diagnostic")
    text = raw.decode("utf8", errors="strict")
    allowed = set(read_json(HARNESS / "pins.json")["allowed_axioms"])
    result = {}
    for name in names:
        found = re.findall(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", text)
        none = re.findall(r"'" + re.escape(name) + r"' does not depend on any axioms", text)
        require(len(found) + len(none) == 1, "Missing or ambiguous named-axiom report")
        actual = sorted({x.strip() for x in found[0].split(",") if x.strip()}) if found else []
        require(set(actual) <= allowed, "Unapproved axiom")
        result[name] = actual
    require(result == expected, "Verdict and fresh named-axiom stream disagree")
    return result


def check_command(command, argv, cwd, timeout):
    require(command["command"] == [str(x) for x in argv], "Recorded command arguments changed")
    require(command["cwd"] == str(cwd), "Recorded command working directory changed")
    require(command["timeout_seconds"] == timeout, "Recorded command timeout changed")


def raw_commands(root, *, allow_cache_retry=False):
    commands = read_json(file_at(root, "commands.json"))
    labels = [c["label"] for c in commands]
    require(len(labels) == len(set(labels)), "Duplicate command label")
    streams = []
    for c in commands:
        successful = c["exit_code"] == 0 and not c.get("timed_out") and not c.get("launch_error")
        optional_cache_failure = allow_cache_retry and c["label"] == "mathlib-cache" and "mathlib-cache-retry" in labels
        require(successful or optional_cache_failure, "Failed command in successful proof/environment")
        pair = []
        for key in ("stdout", "stderr"):
            stream = file_at(root, c[key]["path"])
            require_binding(stream, c[key])
            pair.append(stream.read_bytes())
        streams.append(pair)
    return commands, streams, {label: i for i, label in enumerate(labels)}


def authenticate_environment(environment, runtime):
    environment = Path(environment)
    require_binding(file_at(environment, "runtime.json"), byte_binding((json.dumps(runtime, indent=2, sort_keys=True) + "\n").encode()))
    pins = read_json(HARNESS / "pins.json")
    runtime_key = runtime_identity(runtime)
    result = read_json(file_at(environment, "result.json"))
    require(result["status"] == "prepared" and result["pins"] == runtime["pins"] and result["runtime"] == "runtime.json",
            "Environment result was not prepared at the exact pins")
    require(result["lean_release_archive"]["sha256"] == pins["lean_release_sha256"] and
            result["lean_release_archive"]["bytes"] > 0, "Lean release archive binding mismatch")
    manifest_path = file_at(environment, "lake-manifest.json")
    require_binding(manifest_path, result["formal_manifest"])
    manifest = read_json(manifest_path)
    require(len(manifest["packages"]) == len(pins["packages"]), "Package manifest has duplicate/extra entries")
    require({p["name"]: p["rev"] for p in manifest["packages"]} == pins["packages"], "Formal package manifest revision mismatch")
    commands, streams, labels = raw_commands(environment, allow_cache_retry=True)
    formal = Path(runtime["formal_directory"])
    require(formal.is_absolute(), "Formal directory is not absolute")
    compiler, lake = runtime["compiler"], runtime["lake"]
    required = {"download-lean", "extract-lean", "formal-init", "formal-remote", "formal-fetch",
                "formal-checkout", "compiler-version", "formal-commit", "mathlib-cache", "lake-path"}
    required |= {"package-" + name for name in pins["packages"]}
    require(set(labels) == required or set(labels) == required | {"mathlib-cache-retry"}, "Environment command coverage differs")
    def check(label, argv, cwd, timeout=1800, output=None):
        i = labels[label]
        check_command(commands[i], argv, cwd, timeout)
        if output is not None:
            require(streams[i][0].decode().strip() == output, "Pinned environment command output mismatch: " + label)
    check("formal-init", ["git", "init"], formal)
    check("formal-remote", ["git", "remote", "add", "origin", pins["formal_repository"]], formal)
    check("formal-fetch", ["git", "fetch", "--depth=1", "--no-tags", "origin", pins["formal_commit"]], formal, 600)
    check("formal-checkout", ["git", "checkout", "--detach", pins["formal_commit"]], formal)
    check("compiler-version", [compiler, "--version"], formal, output=runtime["compiler_version"])
    check("formal-commit", ["git", "rev-parse", "HEAD"], formal, output=pins["formal_commit"])
    check("mathlib-cache", [lake, "exe", "cache", "get"], formal)
    if "mathlib-cache-retry" in labels:
        check("mathlib-cache-retry", [lake, "exe", "cache", "get"], formal)
        retry = commands[labels["mathlib-cache-retry"]]
        require(retry["exit_code"] == 0 and not retry.get("timed_out") and not retry.get("launch_error"), "Cache retry failed")
    for name, revision in pins["packages"].items():
        check("package-" + name, ["git", "rev-parse", "HEAD"], formal / ".lake/packages" / name, output=revision)
    check("lake-path", [lake, "env", "printenv", "LEAN_PATH"], formal)
    original_path = streams[labels["lake-path"]][0].decode().strip()
    expected_path = os.pathsep.join([str(formal)] + [str((formal / x).resolve()) for x in original_path.split(os.pathsep) if x])
    require(runtime["vars"]["LEAN_PATH"] == expected_path, "Runtime search path differs from the genuine Lake output")
    download = commands[labels["download-lean"]]
    archive = download["command"][6]
    temp = str(Path(archive).parent)
    check("download-lean", ["curl", "--fail", "--location", "--retry", "3", "--output", archive, pins["lean_release_url"]], temp, 1200)
    toolchain = str(Path(compiler).parent.parent)
    check("extract-lean", ["tar", "--zstd", "-xf", archive, "--strip-components=1", "-C", toolchain], temp, 1200)
    require(runtime["mathlib_root_object"]["bytes"] > 0, "Missing genuine Mathlib root object binding")
    return {"runtime_identity": runtime_key, "result": binding(environment / "result.json"),
            "formal_manifest": binding(manifest_path), "commands": binding(environment / "commands.json"),
            "initial_cache_attempt_exit": commands[labels["mathlib-cache"]]["exit_code"]}


def authenticate_proof(evidence, plan, spec, identity, *, objects_root=None):
    evidence = Path(evidence)
    request_path = file_at(evidence, "request.json")
    require_binding(request_path, spec["request"])
    request = read_json(request_path)
    names = validate_request(plan, spec, request)
    runtime_path = file_at(evidence, "runtime.json")
    runtime = read_json(runtime_path)
    runtime_key = runtime_identity(runtime)
    verdict = read_json(file_at(evidence, "verdict.json"))
    require(verdict.get("status") == "passed", "Shard did not pass all proof gates")
    require(verdict["request"] == binding(request_path) and verdict["runtime"] == binding(runtime_path),
            "Verdict request/runtime binding mismatch")
    require(verdict["source_commit"] == plan["source_commit"], "Verdict source mismatch")
    require(verdict["github_run"] == identity["run_id"] and verdict["github_run_attempt"] == identity["run_attempt"],
            "Artifact is from another run or attempt")
    require(verdict["github_sha"] == identity["control_commit"] and verdict["host_commit"] == identity["control_commit"],
            "Artifact is from another control commit")
    require(verdict.get("registered_stock_verdict") is None, "Unexpected registered verdict")
    commands, streams, labels = raw_commands(evidence)
    expected_build = Path(identity["workspace"]) / "e128-shard-proof/objects"
    expected_repo = Path(identity["workspace"]) / "control"
    check_command(commands[0], [runtime["compiler"], "--version"], expected_build, 1800)
    require(commands[0]["label"] == "compiler-version" and
            read_json(HARNESS / "pins.json")["compiler_commit"].encode() in streams[0][0],
            "Missing actual compiler identity command")
    for label, argv, expected in (("host-commit", ["git", "rev-parse", "HEAD"], identity["control_commit"]),
                                 ("source-commit", ["git", "rev-parse", plan["source_commit"] + "^{commit}"], plan["source_commit"])):
        require(label in labels, "Missing raw commit binding command")
        pos = labels[label]
        check_command(commands[pos], argv, expected_repo, 1800)
        require(streams[pos][0].decode().strip() == expected, "Raw commit output mismatch")
    expected_sources = request["modules"] + request.get("data", [])
    require(len(verdict["sources"]) == len(expected_sources), "Source count mismatch")
    for index, (entry, source) in enumerate(zip(expected_sources, verdict["sources"])):
        require(source["path"] == entry["path"] and bound(source) == bound(entry), "Staged source mismatch")
        require_binding(file_at(evidence, source["snapshot"]), entry)
        matches = [i for i, c in enumerate(commands) if c["label"] == f"source-{index:03d}"]
        require(len(matches) == 1, "Missing immutable source read")
        pos = matches[0]
        require(commands[pos]["command"] == ["git", "show", plan["source_commit"] + ":" + entry["path"]],
                "Source was not read from the exact immutable commit")
        check_command(commands[pos], commands[pos]["command"], expected_repo, 60)
        require(byte_binding(streams[pos][0]) == bound(entry), "Raw immutable source stream mismatch")
    all_modules = names + [request["contract"]["module"]]
    require(verdict["contract"] == {"module": "E128Expected82f0", **bound(request["contract"])},
            "Independent guard binding mismatch")
    require_binding(file_at(evidence, "objects/E128Expected82f0.lean"), request["contract"])
    expected_stages = [(kind, name) for name in all_modules for kind in ("strict_compile", "fresh_kernel")]
    expected_labels = ["compiler-version", "host-commit", "source-commit"]
    expected_labels += [f"source-{i:03d}" for i in range(len(expected_sources))]
    expected_labels += [prefix + name for name in all_modules for prefix in ("compile-", "kernel-")]
    expected_labels += ["named-axioms"]
    require([c["label"] for c in commands] == expected_labels, "Command sequence differs from the unchanged runner")
    require([(s["kind"], s["module"]) for s in verdict["stages"]] == expected_stages,
            "Missing, extra or reordered proof gates")
    used = []
    for stage in verdict["stages"]:
        index = stage["command_index"]
        require(isinstance(index, int) and 0 <= index < len(commands) and stage["exit"] == 0,
                "Invalid successful-stage reference")
        used.append(index)
        name = stage["module"]
        if stage["kind"] == "strict_compile":
            expected = [runtime["compiler"], "-j1", "-DElab.async=false", "-DwarningAsError=true",
                        "-o", module_path(name), module_path(name, ".lean")]
            label = "compile-" + name
            timeout = request.get("compile_timeout_seconds", 1800)
            require(not DIAGNOSTIC.search(b"".join(streams[index])), "Forbidden compile diagnostic")
        else:
            expected = [runtime["checker"], "--verbose", name]
            label = "kernel-" + name
            timeout = request.get("kernel_timeout_seconds", 1800)
        require(commands[index]["command"] == expected and commands[index]["label"] == label,
                "Strict compile/kernel command differs from the reviewed gate")
        check_command(commands[index], expected, expected_build, timeout)
    require(used == sorted(set(used)), "Reused or reordered successful command")
    require([o["module"] for o in verdict["objects"]] == all_modules, "Object list differs from gate coverage")
    objects = {o["module"]: bound(o) for o in verdict["objects"]}
    if objects_root is not None:
        actual = sorted(x for x in all_files(objects_root) if x.endswith(".olean"))
        require(actual == sorted(module_path(n) for n in all_modules), "Unexpected/missing compiled object")
        for name in all_modules:
            require_binding(file_at(objects_root, module_path(name)), objects[name])
    audits = [i for i, c in enumerate(commands) if c["label"] == "named-axioms"]
    require(len(audits) == 1 and audits[0] > max(used), "Missing fresh named-axiom audit")
    pos = audits[0]
    require(commands[pos]["command"] == [runtime["compiler"], "-j1", "-DElab.async=false",
            "-DwarningAsError=true", "E128AxiomAudit82f0.lean"], "Named-axiom gate changed")
    check_command(commands[pos], commands[pos]["command"], expected_build, request.get("compile_timeout_seconds", 1800))
    audit_names = request["theorems"] + ["E128Expected82f0.exact_type"]
    audit_source = "".join("import " + n + "\n" for n in all_modules)
    audit_source += "\n".join("#print axioms " + n for n in audit_names) + "\n"
    require(byte_binding(audit_source.encode()) == verdict["audit_source"], "Axiom audit source changed")
    require_binding(file_at(evidence, "objects/E128AxiomAudit82f0.lean"), verdict["audit_source"])
    check_axioms(b"".join(streams[pos]), audit_names, verdict["named_axioms"])
    return {"runtime_identity": runtime_key, "objects": {n: objects[n] for n in names},
            "verdict": binding(evidence / "verdict.json"), "commands": binding(evidence / "commands.json"),
            "source_commit": request["source_commit"], "request": binding(request_path)}


def copy_file(source, root, relative):
    dest = Path(root).joinpath(*safe_path(relative).parts)
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, dest)
    return dest


def validate_object_inventory(root, entries):
    names = [entry["module"] for entry in entries]
    require(len(names) == len(set(names)), "Duplicate object manifest entry")
    for name in names:
        module_name(name, exported=True)
    expected_paths = ["manifest.json"] + ["objects/" + module_path(n) for n in names]
    require(all_files(root) == sorted(expected_paths), "Extra, missing or reserved object in artifact")
    for entry in entries:
        require_binding(file_at(root, "objects/" + module_path(entry["module"])), entry)


def merge_object_binding(canonical, name, expected, path):
    module_name(name, exported=True)
    if name in canonical:
        require(bound(expected) == canonical[name][0], "Shared dependency object mismatch: " + name)
    else:
        canonical[name] = (bound(expected), path)


def authenticate_materialization(root, plan, identity):
    import gzip
    root = Path(root)
    require(read_json(file_at(root, "plan.json")) == plan, "Materialization used another plan")
    for key, name in (("request", "request.json"), ("materializer", "materialize.py"), ("commit_payload", "commit-payload.txt")):
        require_binding(file_at(root, "control/" + name), plan["source_materialization"][key])
    request = read_json(file_at(root, "control/request.json"))
    report = read_json(file_at(root, "materialization.json"))
    require(report["status"] == "VERIFIED_GIT_OBJECTS_MATERIALIZED" and
            report["wrote_only_content_addressed_git_objects"] is True and
            report["remote_ref_or_commit_created"] is False and
            report["lean_compilation_performed"] is False and
            report["mathematical_or_stock_acceptance"] is False, "Wrong source materialization scope or result")
    require(report["control_commit"] == identity["control_commit"], "Materializer ran from another control checkout")
    require(report["materializer"] == bound(plan["source_materialization"]["materializer"]) and
            report["request"] == bound(plan["source_materialization"]["request"]) and
            report["commit_payload"] == bound(plan["source_materialization"]["commit_payload"]),
            "Source materialization control bindings changed")
    for key in ("base_commit", "base_tree", "derived_tree", "derived_commit", "total_source_bytes"):
        require(report[key] == request[key], "Derived source report and frozen request disagree: " + key)
    require(report["derived_commit"] == plan["source_commit"] and report["derived_tree"] == plan["source_tree"] and
            report["base_commit"] == plan["source_base_commit"], "Derived source report differs from full plan")
    require(report["archive"] == bound(request["archive"]) and report["compressed_manifest"] == bound(request["manifest"]) and
            report["decoded_manifest"] == request["decoded_manifest"], "Archive provenance changed")
    require(report["verified_source_members"] == 1750 and report["new_source_paths"] == 1748,
            "Source member coverage changed")
    require(report["repository_state_before"] == report["repository_state_after"] and
            report["repository_state_before"]["head"] == identity["control_commit"], "Materializer changed repository state")
    preserved = {x["path"] for x in report["existing_sources_preserved"]}
    require(preserved == {"lemmas/E128Session82f0/FullExplicit/Baseline/Cell0028.lean",
                          "lemmas/E128Session82f0/FullExplicit/Baseline/Cell0029.lean"}, "Wrong preserved source set")
    workload_path = file_at(root, "workload.json.gz")
    require_binding(workload_path, plan["workload"]["gzip"])
    workload_raw = gzip.decompress(workload_path.read_bytes())
    require(len(workload_raw) == plan["workload"]["decoded"]["bytes"] and
            hashlib.sha256(workload_raw).hexdigest() == plan["workload"]["decoded"]["sha256"], "Decoded workload binding changed")
    workload = json.loads(workload_raw)
    assignments = workload["proposal_16_balanced_shards"]
    require(len(assignments) == 16, "Wrong frozen workload size")
    for shard, assignment in zip(plan["shards"], assignments):
        require(shard["id"] == f"s{assignment['shard']:02d}" and
                shard["cell_ids"] == [f"baseline:{i}" for i in assignment["leaf_ids"]],
                "Shard assignment differs from the frozen workload")
    commands, streams, labels = raw_commands(root)
    require([x["label"] for x in commands] == ["frozen-workload", "materialize-exact-source"],
            "Source materialization command coverage changed")
    workspace = Path(identity["workspace"])
    repo = workspace / "control"
    check_command(commands[0], ["git", "show", plan["source_base_commit"] + ":" + plan["workload"]["gzip"]["path"]], repo, 60)
    require(streams[0][0] == workload_path.read_bytes() and streams[0][1] == b"", "Frozen workload raw read changed")
    expected_output = workspace / "e128-source/materialization.json"
    check_command(commands[1], ["python3", "-I", str(repo / plan["source_materialization"]["materializer"]["path"]),
        "--repository", str(repo), "--request", str(repo / plan["source_materialization"]["request"]["path"]),
        "--output", str(expected_output), "--write"], workspace, 300)
    require(streams[1][1] == b"", "Source materialization emitted an unexpected diagnostic")
    summary = {k: report[k] for k in ("status", "derived_tree", "derived_commit", "verified_source_members", "lean_compilation_performed")}
    require(json.loads(streams[1][0]) == summary, "Raw materializer summary differs from its report")
    result = read_json(file_at(root, "result.json"))
    require(result["status"] == "materialized" and result["identity"] == identity and
            result["plan"] == binding(root / "plan.json") and result["materialization"] == binding(root / "materialization.json"),
            "Source wrapper result binding changed")
    return {"report": binding(root / "materialization.json"), "commands": binding(root / "commands.json"),
            "result": binding(root / "result.json"), "derived_commit": report["derived_commit"],
            "derived_tree": report["derived_tree"], "base_commit": report["base_commit"],
            "verified_source_members": report["verified_source_members"]}


def package(plan_path, shard_id, proof, environment, materialization, receipt, objects):
    plan = validate_plan(read_json(plan_path))
    spec = shard_spec(plan, shard_id)
    identity = github_identity()
    proof = Path(proof).resolve()
    checked = authenticate_proof(proof, plan, spec, identity, objects_root=proof / "objects")
    require_binding(file_at(environment, "runtime.json"), binding(proof / "runtime.json"))
    environment_auth = authenticate_environment(environment, read_json(proof / "runtime.json"))
    source_auth = authenticate_materialization(materialization, plan, identity)
    receipt, objects = empty_directory(receipt), empty_directory(objects)
    for p in all_files(proof):
        # Preserve every raw process stream.  Compiled objects are transported
        # separately; original SHA256SUMS remains an explicitly historical index.
        if p.startswith("objects/") and not p.endswith(".lean"):
            continue
        name = "original-produced-SHA256SUMS" if p == "SHA256SUMS" else p
        copy_file(file_at(proof, p), receipt, "evidence/" + name)
    for p in all_files(environment):
        copy_file(file_at(environment, p), receipt, "environment/" + p)
    for p in all_files(materialization):
        copy_file(file_at(materialization, p), receipt, "source-materialization/" + p)
    copy_file(plan_path, receipt, "plan.json")
    for name in ("run.py", "prepare.py", "common.py", "pins.json"):
        copy_file(HARNESS / name, receipt, "control/harness/" + name)
    for source in sorted(HERE.glob("*.py")):
        copy_file(source, receipt, "control/shards-full/" + source.name)
    exported = []
    for name in spec["exports"]:
        src = file_at(proof / "objects", module_path(name))
        copy_file(src, objects, "objects/" + module_path(name))
        exported.append({"module": name, **checked["objects"][name]})
    files = [{"path": p, **binding(file_at(receipt, p))} for p in all_files(receipt)]
    bundle = {"schema_version": 1, "kind": "E128_FULL_D1_CHECKED_OBJECT_BUNDLE",
              "shard_id": shard_id, "cell_ids": spec["cell_ids"], "identity": identity,
              "plan": binding(plan_path), "authentication": checked, "environment_authentication": environment_auth,
              "source_materialization": source_auth, "objects": exported,
              "receipt_files": files, "reserved_guard_audit_objects_exported": False,
              "registered_stock_verdict": None, "whole_domain_binding": False}
    write_json(receipt / "bundle.json", bundle)
    write_json(objects / "manifest.json", {"schema_version": 1, "shard_id": shard_id,
               "identity": identity, "bundle": binding(receipt / "bundle.json"), "objects": exported})
    index = "".join(binding(file_at(receipt, p))["sha256"] + "  " + p + "\n" for p in all_files(receipt))
    (receipt / "receipt-SHA256SUMS").write_bytes(index.encode())
    return bundle


def validate_bundle(plan_path, shard_id, receipt, objects, identity):
    plan = validate_plan(read_json(plan_path))
    spec = shard_spec(plan, shard_id)
    receipt, objects = Path(receipt), Path(objects)
    bundle_path = file_at(receipt, "bundle.json")
    bundle = read_json(bundle_path)
    require(bundle.get("kind") == "E128_FULL_D1_CHECKED_OBJECT_BUNDLE", "Wrong bundle kind")
    require(bundle["identity"] == identity and bundle["shard_id"] == shard_id,
            "Bundle run/control/shard binding mismatch")
    require(bundle["plan"] == binding(plan_path) and bundle["cell_ids"] == spec["cell_ids"], "Bundle plan/coverage mismatch")
    require(bundle["reserved_guard_audit_objects_exported"] is False and bundle["whole_domain_binding"] is False,
            "Unexpected bundle scope")
    entries = bundle["receipt_files"]
    paths = [e["path"] for e in entries]
    require(len(paths) == len(set(paths)), "Duplicate receipt entry")
    require(all_files(receipt) == sorted(paths + ["bundle.json", "receipt-SHA256SUMS"]), "Extra or missing receipt file")
    for entry in entries:
        require_binding(file_at(receipt, entry["path"]), entry)
    index = "".join(binding(file_at(receipt, p))["sha256"] + "  " + p + "\n"
                    for p in all_files(receipt) if p != "receipt-SHA256SUMS")
    require(file_at(receipt, "receipt-SHA256SUMS").read_bytes() == index.encode(), "Receipt-only index mismatch")
    require_binding(file_at(receipt, "plan.json"), binding(plan_path))
    for name in ("run.py", "prepare.py", "common.py", "pins.json"):
        require_binding(file_at(receipt, "control/harness/" + name), binding(HARNESS / name))
    for source in sorted(HERE.glob("*.py")):
        require_binding(file_at(receipt, "control/shards-full/" + source.name), binding(source))
    checked = authenticate_proof(receipt / "evidence", plan, spec, identity)
    require(checked == bundle["authentication"], "Raw proof and bundle authentication disagree")
    environment_auth = authenticate_environment(receipt / "environment", read_json(receipt / "evidence/runtime.json"))
    require(environment_auth == bundle["environment_authentication"], "Raw environment and bundle authentication disagree")
    source_auth = authenticate_materialization(receipt / "source-materialization", plan, identity)
    require(source_auth == bundle["source_materialization"], "Raw source derivation and bundle authentication disagree")
    require([e["module"] for e in bundle["objects"]] == spec["exports"], "Wrong exported object set")
    object_manifest = read_json(file_at(objects, "manifest.json"))
    require(object_manifest == {"schema_version": 1, "shard_id": shard_id, "identity": identity,
            "bundle": binding(bundle_path), "objects": bundle["objects"]}, "Receipt/object artifact binding mismatch")
    validate_object_inventory(objects, bundle["objects"])
    for entry in bundle["objects"]:
        module_name(entry["module"], exported=True)
        require(bound(entry) == checked["objects"][entry["module"]], "Object was not the kernel-checked object")
        require_binding(file_at(objects, "objects/" + module_path(entry["module"])), entry)
    return bundle


def import_bundles(plan_path, inputs, build, identity):
    plan = validate_plan(read_json(plan_path))
    require(sorted(inputs) == [s["id"] for s in plan["shards"]], "Missing or unexpected full shard bundle")
    build = Path(build)
    require(build.is_dir() and not any(build.iterdir()), "Import destination must be fresh")
    canonical, runtime, receipts = {}, None, []
    # Validate all16 complete bundles and every shared object before copying any.
    for spec in plan["shards"]:
        shard_id = spec["id"]
        receipt, objects = inputs[shard_id]
        bundle = validate_bundle(plan_path, shard_id, receipt, objects, identity)
        current_runtime = bundle["authentication"]["runtime_identity"]
        require(runtime is None or runtime == current_runtime, "Shard runtime closure mismatch")
        runtime = current_runtime
        receipts.append({"shard_id": shard_id, "bundle": binding(Path(receipt) / "bundle.json"),
                         "cell_ids": bundle["cell_ids"]})
        for entry in bundle["objects"]:
            name = entry["module"]
            merge_object_binding(canonical, name, entry, file_at(objects, "objects/" + module_path(name)))
    require(sorted(canonical) == plan["assembly"]["imported_modules"], "Imported coverage mismatch")
    for name, (expected, source) in canonical.items():
        require_binding(copy_file(source, build, module_path(name)), expected)
    return {"identity": identity, "plan": binding(plan_path), "shards": receipts,
            "runtime_identity": runtime, "objects": [{"module": n, **canonical[n][0]} for n in sorted(canonical)],
            "cell_ids": plan["expected_cell_ids"], "whole_domain_binding": False,
            "serialized_imported_object_bytes": sum(value[0]["bytes"] for value in canonical.values()),
            "serialized_common_object_bytes": sum(canonical[name][0]["bytes"] for name in plan["common_modules"]),
            "serialized_leaf_object_bytes": sum(canonical[name][0]["bytes"] for name in canonical if name not in plan["common_modules"]),
            "serialized_object_bytes_are_not_peak_memory_measurements": True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", required=True)
    parser.add_argument("--shard", required=True)
    parser.add_argument("--proof", required=True)
    parser.add_argument("--environment", required=True)
    parser.add_argument("--materialization", required=True)
    parser.add_argument("--receipt", required=True)
    parser.add_argument("--objects", required=True)
    args = parser.parse_args()
    bundle = package(args.plan, args.shard, args.proof, args.environment, args.materialization, args.receipt, args.objects)
    print(json.dumps({"status": "SOURCE_BOUND_OBJECT_BUNDLE_PREPARED", "shard": args.shard,
                      "objects": len(bundle["objects"]), "whole_domain_binding": False}))


if __name__ == "__main__":
    main()
