#!/usr/bin/env python3
"""Targeted diagnostic continuation, never full Fin10 or registered acceptance.

Import exactly 54 authenticated successful objects from one failed geometry run.
Compile and independently kernel-check RouterFinal and HeavyMesh in a bounded child.
The production geometry and full donor verifiers are unchanged.
"""
import argparse
import io
import json
import os
from pathlib import Path
import re
import sys
import zipfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
HARNESS = HERE.parent / "harness"
sys.path.insert(0, str(HARNESS))
sys.path.insert(0, str(HERE))
from common import Recorder, binding, require_binding, utc, write_json
from validate import source_tokens
import recover_geometry as prior

SOURCE_COMMIT = "a566d2f8ce0a2c83cfb3bdc16dc7d767861f9971"
SOURCE_TREE = "152d47f6394e2304697e8acb77f9ac50963857bf"
READER_BLOB = "75deb3b5d91380597d2ad9462f584ed6d47f0632"
ROOT = "verification/erdos128/session-3kmy/"
GEOMETRY_TARGETS = ["RouterFinal", "HeavyMesh", "OriginalSparseMesh", "GeometryContracts3kmy"]
COMPILE_TARGETS = ["RouterFinal", "HeavyMesh"]
AUDIT_THEOREMS = ["W160RouterFinal.finish", "W160ConcreteFan.heavy_mesh"]
ROUTER = {
    "bytes": 2885,
    "sha256": "ce4dca4c53a945a0cfa56618634b54540582885a3e280bae72a592e2035d41d7",
    "git_blob": "4ef80b468ff90478d828284a422d3ec8d54c911b",
}
GEOMETRY_THEOREMS = [
    "W160ConcreteFan.heavy_mesh",
    "W160ConcreteFan.sparse_of_cells",
    "GeometryContracts3kmy.rows_identity",
    "GeometryContracts3kmy.neighbors_identity",
    "GeometryContracts3kmy.heavy_mesh_literal",
    "GeometryContracts3kmy.certificate_meaning",
    "GeometryContracts3kmy.sparse_of_cells_literal",
]
DIAGNOSTIC = re.compile(rb"\b(?:error|warning):|sorryAx|declaration uses .sorry.")
KERNEL_BAD = re.compile(rb"\berror:|sorryAx|declaration uses .sorry.")
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir")


def check(condition, label):
    if not condition:
        raise ValueError(label)


RESOURCE_FRACTION_NUMERATOR = 3
RESOURCE_FRACTION_DENOMINATOR = 5
MINIMUM_LIMIT_BYTES = 512 * 1024 * 1024


def resource_snapshot():
    """Observe Linux host/cgroup budgets; no limit is raised or changed here."""
    import resource
    mem = {}
    for line in Path("/proc/meminfo").read_text().splitlines():
        fields = line.replace(":", "").split()
        if len(fields) >= 2 and fields[0] in {"MemTotal", "MemAvailable"}:
            check(len(fields) == 3 and fields[2] == "kB", "Unexpected Linux memory units")
            mem[fields[0]] = int(fields[1]) * 1024
    check(set(mem) == {"MemTotal", "MemAvailable"} and all(x > 0 for x in mem.values()),
          "Cannot determine physical/available runner memory")

    def unescape_mount(value):
        return re.sub(r"\\([0-7]{3})", lambda m: chr(int(m.group(1), 8)), value)

    groups = []
    for line in Path("/proc/self/cgroup").read_text().splitlines():
        hierarchy, controllers, path = line.split(":", 2)
        if controllers == "" or "memory" in controllers.split(","):
            groups.append(("cgroup2" if controllers == "" else "cgroup", path))
    cgroup_rows = []
    seen = set()
    mapped_groups = set()
    for line in Path("/proc/self/mountinfo").read_text().splitlines():
        before, separator, after = line.partition(" - ")
        if not separator:
            continue
        left, right = before.split(), after.split()
        if len(left) < 5 or len(right) < 3 or right[0] not in {"cgroup", "cgroup2"}:
            continue
        if right[0] == "cgroup" and "memory" not in right[2].split(","):
            continue
        mount_root = Path(unescape_mount(left[3]))
        mount = Path(unescape_mount(left[4]))
        for kind, group_path in groups:
            if kind != right[0]:
                continue
            group = Path(group_path)
            try:
                tail = group.relative_to(mount_root)
            except ValueError:
                continue
            current = mount / tail
            mapped_groups.add((kind, group_path))
            check(current == mount or mount in current.parents, "Escaping cgroup mount")
            while True:
                limit_file = current / ("memory.max" if kind == "cgroup2" else "memory.limit_in_bytes")
                usage_file = current / ("memory.current" if kind == "cgroup2" else "memory.usage_in_bytes")
                if limit_file.is_file() and str(limit_file) not in seen:
                    seen.add(str(limit_file))
                    raw = limit_file.read_text().strip()
                    finite = None if raw == "max" else int(raw)
                    # Linux cgroup v1 uses a value near LONG_MAX for no finite limit.
                    if finite is not None and finite >= 2 ** 60:
                        finite = None
                    check(finite is None or finite > 0, "Invalid cgroup memory limit")
                    usage = int(usage_file.read_text().strip()) if usage_file.is_file() else None
                    check(usage is None or usage >= 0, "Invalid cgroup memory usage")
                    cgroup_rows.append({
                        "limit_file": str(limit_file), "raw_limit": raw, "limit_bytes": finite,
                        "usage_file": str(usage_file), "usage_bytes": usage,
                        "headroom_bytes": None if finite is None or usage is None
                        else max(0, finite - usage),
                    })
                if current == mount:
                    break
                current = current.parent
    observation_errors = []
    if not set(groups) <= mapped_groups:
        observation_errors.append("Unable to map all process memory cgroups")
    if groups and not cgroup_rows:
        observation_errors.append("Memory cgroup exists but no controls were read")
    if any(row["limit_bytes"] is not None and row["usage_bytes"] is None for row in cgroup_rows):
        observation_errors.append("Finite cgroup memory limit has no readable current usage")

    candidates = [
        {"kind": "physical_total", "bytes": mem["MemTotal"]},
        {"kind": "physical_available", "bytes": mem["MemAvailable"]},
    ]
    for row in cgroup_rows:
        if row["limit_bytes"] is not None:
            candidates.append({"kind": "cgroup_limit", "path": row["limit_file"],
                               "bytes": row["limit_bytes"]})
        if row["headroom_bytes"] is not None:
            candidates.append({"kind": "cgroup_headroom", "path": row["usage_file"],
                               "bytes": row["headroom_bytes"]})
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    for name, value in (("inherited_soft_RLIMIT_AS", soft), ("inherited_hard_RLIMIT_AS", hard)):
        if value != resource.RLIM_INFINITY:
            check(value >= 0, "Invalid inherited address-space limit")
            candidates.append({"kind": name, "bytes": value})
    budget = min(row["bytes"] for row in candidates)
    cap = budget * RESOURCE_FRACTION_NUMERATOR // RESOURCE_FRACTION_DENOMINATOR
    cap = cap // (1024 * 1024) * (1024 * 1024)
    status = {}
    for line in Path("/proc/self/status").read_text().splitlines():
        if line.startswith(("VmSize:", "VmRSS:")):
            fields = line.split()
            check(fields[2] == "kB", "Unexpected process memory units")
            status[fields[0].rstrip(":")] = int(fields[1]) * 1024
    return {
        "schema_version": 1, "kind": "E128_HEAVY_MESH_CHILD_RESOURCE_REPORT",
        "status": "observed" if not observation_errors else "unusable_missing_cgroup_bounds",
        "observation_errors": observation_errors,
        "session_id": "sess-20261214-0602-3kmy", "observed_at_utc": utc(),
        "physical_memory_bytes": mem, "cgroups": cgroup_rows,
        "candidate_budgets": candidates, "limiting_budget_bytes": budget,
        "fraction": [RESOURCE_FRACTION_NUMERATOR, RESOURCE_FRACTION_DENOMINATOR],
        "proposed_RLIMIT_AS_bytes": cap if not observation_errors else None,
        "minimum_useful_limit_bytes": MINIMUM_LIMIT_BYTES,
        "inherited_RLIMIT_AS": {"soft": soft, "hard": hard},
        "current_process_memory_bytes": status,
        "interpretation": "RLIMIT_AS constrains virtual address space of the proof process and its children. "
                          "It is not a measurement of peak resident memory or proof of an earlier OOM. "
                          "The workflow shell, runner and later artifact upload remain outside this limit.",
    }


def apply_child_resource_limit(report_path, rec):
    import resource
    old_raw = Path(report_path).read_bytes()
    old = json.loads(old_raw)
    check(old.get("kind") == "E128_HEAVY_MESH_CHILD_RESOURCE_REPORT"
          and old.get("schema_version") == 1
          and old.get("fraction") == [3, 5], "Invalid pre-proof resource report")
    current = resource_snapshot()
    (rec.root / "resource-report-before-proof.json").write_bytes(old_raw)
    write_json(rec.root / "resource-report-current.json", current)
    check(old.get("status") == current.get("status") == "observed",
          "Cannot enforce a safe bound without complete memory/cgroup observations")
    # Re-observe the runner and take the lower cap; never rely only on a stale report.
    prior_cap = old.get("proposed_RLIMIT_AS_bytes")
    check(type(prior_cap) is int and prior_cap >= 0, "Invalid reported address-space cap")
    cap = min(prior_cap, current["proposed_RLIMIT_AS_bytes"])
    check(cap >= MINIMUM_LIMIT_BYTES, "Insufficient observed memory for a bounded proof child")
    check(cap > current["current_process_memory_bytes"].get("VmSize", 0) + 256 * 1024 * 1024,
          "Bounded child would start too near its address-space ceiling")
    before = resource.getrlimit(resource.RLIMIT_AS)
    resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
    after = resource.getrlimit(resource.RLIMIT_AS)
    check(after == (cap, cap), "Address-space limit was not applied exactly")
    result = {
        "before": {"soft": before[0], "hard": before[1]},
        "after": {"soft": after[0], "hard": after[1]},
        "applied_RLIMIT_AS_bytes": cap,
        "pre_proof_report": binding(rec.root / "resource-report-before-proof.json"),
        "fresh_report": binding(rec.root / "resource-report-current.json"),
        "scope": "This Python proof child and inherited compiler/checker processes only.",
    }
    write_json(rec.root / "resource-limit-applied.json", result)
    print("E128_HEAVY_MESH_CHILD_RESOURCE_LIMIT " + json.dumps(result, sort_keys=True), flush=True)
    return result



def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repository")
    ap.add_argument("--source-commit")
    ap.add_argument("--runtime")
    ap.add_argument("--output")
    ap.add_argument("--resource-report", required=True)
    ap.add_argument("--report-resources", action="store_true")
    args = ap.parse_args()
    if args.report_resources:
        snapshot = resource_snapshot()
        path = Path(args.resource_report).resolve()
        path.parent.mkdir(parents=True, exist_ok=True)
        write_json(path, snapshot)
        print(json.dumps(snapshot, sort_keys=True), flush=True)
        return 0
    if not all((args.repository, args.source_commit, args.runtime, args.output)):
        ap.error("proof mode requires repository, source-commit, runtime and output")
    repo = Path(args.repository).resolve()
    runtime_path = Path(args.runtime).resolve()
    rec = Recorder(args.output)
    build = rec.root / "objects"
    build.mkdir()
    result = {
        "schema_version": 1,
        "kind": "BOUNDED_HEAVY_MESH_DIAGNOSTIC_PROBE",
        "status": "running", "phase": "resource_environment", "started_at_utc": utc(),
        "session_id": "sess-20261214-0602-3kmy",
        "source_commit": args.source_commit,
        "github_run": os.environ.get("GITHUB_RUN_ID"),
        "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "github_sha": os.environ.get("GITHUB_SHA"),
        "registered_stock_verdict": None, "full_donor_acceptance": None,
        "scope": "54 prior successful objects; two fresh RouterFinal/HeavyMesh modules; two named axiom audits. "
                 "Uncompiled OriginalSparseMesh and GeometryContracts3kmy sources are authenticated only. "
                 "No full geometry, sparse-half donor or registered acceptance. Full verifier remains required.",
        "targets": COMPILE_TARGETS, "geometry_source_tail": GEOMETRY_TARGETS, "stages": [], "sources": [], "objects": [],
        "probe_source": binding(Path(__file__)),
    }
    try:
        result["resource_limit"] = apply_child_resource_limit(args.resource_report, rec)
        result["phase"] = "authentication_and_proof"
        check(args.source_commit == SOURCE_COMMIT, "Unreviewed patched source commit")
        check(binding(HERE / "recover_geometry.py")["git_blob"] == READER_BLOB,
              "Authenticated prior diagnostic reader changed")
        check(os.environ.get("GITHUB_REPOSITORY") == prior.REPOSITORY,
              "Wrong hosted repository")
        token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
        check(bool(token), "Read-only Actions token missing")
        old_dir = rec.root / "prior"
        old_dir.mkdir()
        # Reuse the exact accepted metadata/redirect/ZIP/request authentication.
        # A second exact-digest download supplies objects without altering that reader.
        prior.inspect(token, old_dir)
        archive = prior.archive_bytes(token)
        (old_dir / "geometry-original.zip").write_bytes(archive)
        old_request = json.loads((old_dir / "request.json").read_bytes())
        old_runtime = json.loads((old_dir / "runtime.json").read_bytes())
        old_verdict = json.loads((old_dir / "verdict.json").read_bytes())
        commands = json.loads((old_dir / "commands.json").read_bytes())
        runtime = json.loads(runtime_path.read_bytes())
        (rec.root / "runtime.json").write_bytes(runtime_path.read_bytes())
        result["runtime"] = binding(runtime_path)
        result["prior_request"] = binding(old_dir / "request.json")
        result["prior_artifact"] = {
            "id": prior.ARTIFACT_ID, "run_id": prior.RUN_ID,
            "event_commit": prior.EVENT_COMMIT, "source_commit": prior.SOURCE_COMMIT,
            "bytes": prior.ARTIFACT_BYTES, "sha256": prior.ARTIFACT_SHA256,
        }
        check(len(commands) == 171, "Unexpected original command coverage")
        check(old_request["theorems"] == GEOMETRY_THEOREMS, "Original named theorem set changed")
        check(old_verdict.get("common_reuse", {}).get("fresh_current_kernel_status") == "passed"
              and old_verdict["common_reuse"].get("fresh_current_kernel_count") == 8,
              "Original common kernel gate missing")
        for filename, expected in old_request["harness_files"].items():
            check(re.fullmatch(r"[A-Za-z0-9_.-]+", filename), "Unsafe harness name")
            require_binding(HARNESS / filename, expected)
        pins = json.loads((HARNESS / "pins.json").read_bytes())
        require_binding(HARNESS / "pins.json", old_request["pins"])
        for key in ("schema_version", "status", "pins", "compiler_version",
                    "package_revisions", "mathlib_root_object", "binaries"):
            check(runtime.get(key) == old_runtime.get(key), "Changed runtime fingerprint: " + key)
        check(runtime["status"] == "prepared"
              and runtime["package_revisions"] == pins["packages"],
              "Unprepared or incorrectly pinned runtime")
        for name in ("lean", "leanchecker", "lake"):
            binary = Path(runtime[{"lean": "compiler", "leanchecker": "checker", "lake": "lake"}[name]])
            require_binding(binary, runtime["binaries"][name])
        formal = Path(runtime["formal_directory"])
        require_binding(formal / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean",
                        runtime["mathlib_root_object"])
        compiler, checker = Path(runtime["compiler"]), Path(runtime["checker"])
        env = {k: v for k, v in os.environ.items() if k not in {"GH_TOKEN", "GITHUB_TOKEN"}}
        env.update(runtime["vars"])
        env["LEAN_PATH"] = str(build) + os.pathsep + env["LEAN_PATH"]
        _, version, _ = rec.run("compiler-version", [compiler, "--version"], cwd=build, env=env)
        check(version.decode().strip() == runtime["compiler_version"], "Changed compiler identity")

        def committed(path, label):
            check(not Path(path).is_absolute() and ".." not in Path(path).parts
                  and ":" not in path, "Unsafe committed path")
            _, data, _ = rec.run(label, ["git", "show", SOURCE_COMMIT + ":" + path],
                                cwd=repo, timeout=60)
            return data

        _, commit, _ = rec.run("source-commit", ["git", "rev-parse", SOURCE_COMMIT + "^{commit}"], cwd=repo)
        check(commit.decode().strip() == SOURCE_COMMIT, "Changed source commit resolution")
        _, tree, _ = rec.run("source-tree", ["git", "rev-parse", SOURCE_COMMIT + "^{tree}"], cwd=repo)
        result["source_tree"] = tree.decode().strip()
        check(result["source_tree"] == SOURCE_TREE, "Changed immutable source tree")
        manifest_raw = committed(ROOT + "geometry/source-manifest.json", "source-manifest")
        (rec.root / "source-manifest.json").write_bytes(manifest_raw)
        manifest = json.loads(manifest_raw)
        result["source_manifest"] = binding(rec.root / "source-manifest.json")
        check(manifest["kind"] == old_request["kind"]
              and manifest["repair_scope"] == old_request["repair_scope"]
              and manifest["theorems"] == GEOMETRY_THEOREMS, "Changed geometry scope")
        old_entries = old_request["modules"] + [old_request["contract"]]
        entries = manifest["modules"] + [manifest["contract"]]
        names = [x["module"] for x in entries]
        check(len(names) == 58 and len(set(names)) == 58
              and names == [x["module"] for x in old_entries]
              and names[-4:] == GEOMETRY_TARGETS, "Changed complete source module set/order")
        deps = names[:-4]
        common = old_request["imported_modules"]
        check(len(common) == 8 and set(common) <= set(deps), "Changed common object set")
        check(manifest["imported_modules"] == common
              and manifest["compiled_modules"] == old_request["compiled_modules"]
              and manifest["data"] == old_request["data"][:-1]
              and len(old_request["data"]) == len(manifest["data"]) + 1
              and old_request["data"][-1]["path"] == ROOT + "history/common-reuse.json",
              "Changed source partition or frozen common provenance data")
        for old, new in zip(old_entries, entries):
            check(old["module"] == new["module"] and old["path"] == new["path"],
                  "Changed source module/path correspondence")
            expected = ROUTER if new["module"] == "RouterFinal" else old
            check(all(new[k] == expected[k] for k in ("bytes", "sha256", "git_blob")),
                  "Unreviewed source change: " + new["module"])
        check(manifest["contract"] == old_request["contract"], "Independent literal guard changed")

        with zipfile.ZipFile(io.BytesIO(archive)) as zf:
            members = zf.infolist()
            check(len(members) == len({x.filename for x in members}), "Duplicate archive member")
            by_name = {}
            for info in members:
                prior.safe_member_name(info.filename)
                check(((info.external_attr >> 16) & 0o170000) in (0, 0o040000, 0o100000),
                      "Nonregular archive member")
                by_name[info.filename] = info
            sums = {}
            for line in (old_dir / "SHA256SUMS").read_text().splitlines():
                sha, sep, name = line.partition("  ")
                prior.safe_member_name(name)
                check(sep and re.fullmatch("[a-f0-9]{64}", sha) and name not in sums,
                      "Invalid original digest index")
                sums[name] = sha

            def read(name):
                prior.safe_member_name(name)
                key = prior.PREFIX + name
                check(key in by_name and not by_name[key].is_dir(), "Missing archived member")
                check(0 <= by_name[key].file_size <= prior.MAX_MEMBER_BYTES, "Oversized archived member")
                data = zf.read(key)
                check(len(data) == by_name[key].file_size
                      and sums.get(name) == prior.digest(data), "Archived member digest mismatch")
                return data

            for i, (old, new) in enumerate(zip(old_entries, entries)):
                module = new["module"]
                check(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", module), "Nonflat geometry module")
                source = committed(new["path"], "source-" + str(i).zfill(3))
                prior.require_binding(source, new, "Patched committed source binding")
                source_tokens(source.decode(), new["path"])
                if module in deps:
                    old_source = read("objects/" + module + ".lean")
                    prior.require_binding(old_source, old, "Original dependency source binding")
                    check(source == old_source, "Changed reused dependency source/import bytes")
                path = build / (module + ".lean")
                path.write_bytes(source)
                result["sources"].append({"module": module, "path": new["path"], **binding(path)})
            for i, entry in enumerate(old_request["data"]):
                data = committed(entry["path"], "data-" + str(i).zfill(3))
                prior.require_binding(data, entry, "Changed immutable geometry data")
            for i, (filename, expected) in enumerate(old_request["harness_files"].items()):
                data = committed(ROOT + "harness/" + filename, "control-" + str(i).zfill(3))
                prior.require_binding(data, expected, "Changed committed verification control")

            old_objects = old_verdict["objects"]
            check(len(old_objects) == 54 and {x["module"] for x in old_objects} == set(deps),
                  "Wrong accepted original object coverage")
            object_map = {x["module"]: x for x in old_objects}
            expected_stages = []
            for module in common:
                expected_stages.append(("fresh_kernel_imported", module))
            for module in deps:
                if module not in common:
                    expected_stages.extend([("strict_compile", module), ("fresh_kernel", module)])
            stages = old_verdict["stages"]
            check([(x["kind"], x["module"]) for x in stages] == expected_stages,
                  "Original successful stage coverage/order mismatch")
            indices = [x["command_index"] for x in stages]
            check(len(indices) == len(set(indices)) and indices == sorted(indices),
                  "Original stage command indices not unique/ordered")
            accepted_commands = []
            for stage in stages:
                module = stage["module"]
                row = commands[stage["command_index"]]
                check(row["exit_code"] == 0 and stage["exit"] == 0
                      and not row.get("timed_out") and not row.get("launch_error"),
                      "Original successful stage lacks exit zero")
                compile_stage = stage["kind"] == "strict_compile"
                label = ("compile-" if compile_stage else
                         "kernel-imported-" if module in common else "kernel-") + module
                expected_cmd = ([old_runtime["compiler"], "-j1", "-DElab.async=false",
                                 "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"]
                                if compile_stage else [old_runtime["checker"], "--verbose", module])
                check(row["label"] == label and row["command"] == expected_cmd,
                      "Original successful command binding mismatch")
                combined = b""
                for channel in ("stdout", "stderr"):
                    stream = row[channel]
                    check(re.fullmatch(r"[0-9]{4}-[A-Za-z0-9_.-]+\." + channel, stream["path"]),
                          "Unsafe original stream path")
                    raw = read(stream["path"])
                    prior.require_binding(raw, stream, "Original successful stream binding")
                    (old_dir / stream["path"]).write_bytes(raw)
                    combined += raw
                check(not (DIAGNOSTIC if compile_stage else KERNEL_BAD).search(combined),
                      "Original accepted stage contains forbidden diagnostic")
                accepted_commands.append({"module": module, "kind": stage["kind"],
                                          "command_index": stage["command_index"]})
            copied = []
            for module in deps:
                obj = object_map[module]
                check(obj["mode"] == ("historical_object" if module in common else "strict_compile"),
                      "Original object mode mismatch")
                raw = read("objects/" + module + ".olean")
                prior.require_binding(raw, obj, "Original accepted object binding")
                for suffix in SUFFIXES:
                    member = "objects/" + module + suffix
                    if prior.PREFIX + member not in by_name:
                        continue
                    raw = read(member)
                    dest = build / (module + suffix)
                    dest.write_bytes(raw)
                    copied.append({"path": dest.name, **binding(dest)})
            check(all(not (build / (module + ".olean")).exists() for module in GEOMETRY_TARGETS),
                  "A failed or unaccepted target object was imported")
        result["inherited"] = {
            "modules": deps, "module_count": 54, "common_count": 8,
            "prior_strict_compile_count": 46, "prior_fresh_kernel_count": 54,
            "accepted_commands": accepted_commands, "copied_objects": copied,
            "scope": "Authenticated earlier successful stages, not relabelled current execution.",
        }

        def check_basis():
            for entry in copied:
                require_binding(build / entry["path"], entry)

        for module in COMPILE_TARGETS:
            src, obj = build / (module + ".lean"), build / (module + ".olean")
            _, stdout, stderr = rec.run("compile-" + module,
                [compiler, "-j1", "-DElab.async=false", "-DwarningAsError=true", "-o", obj.name, src.name],
                cwd=build, env=env, timeout=1800)
            check(not DIAGNOSTIC.search(stdout + stderr) and obj.is_file() and obj.stat().st_size > 0,
                  "Forbidden compile diagnostic or absent object: " + module)
            result["stages"].append({"kind": "strict_compile", "module": module,
                                      "command_index": len(rec.commands) - 1, "exit": 0})
            compiled_object = {"module": module, **binding(obj)}
            _, stdout, stderr = rec.run("kernel-" + module, [checker, "--verbose", module],
                                       cwd=build, env=env, timeout=1800)
            check(not KERNEL_BAD.search(stdout + stderr), "Forbidden kernel diagnostic: " + module)
            require_binding(obj, compiled_object)
            result["objects"].append(compiled_object)
            result["stages"].append({"kind": "fresh_kernel", "module": module,
                                      "command_index": len(rec.commands) - 1, "exit": 0})
            check_basis()
            write_json(rec.root / "progress.json", result)
        expected_stages = [(kind, module) for module in COMPILE_TARGETS
                           for kind in ("strict_compile", "fresh_kernel")]
        check([(s["kind"], s["module"]) for s in result["stages"]] == expected_stages,
              "Wrong exact two-module compile/kernel coverage")
        checked_modules = deps + COMPILE_TARGETS
        check(len(checked_modules) == len(set(checked_modules)) == 56,
              "Wrong exact audit import coverage")
        check(set(GEOMETRY_TARGETS[2:]).isdisjoint(checked_modules),
              "Audit would import an uncompiled continuation")
        audit = build / "E128HeavyMeshProbeAxioms3kmy.lean"
        audit.write_text("".join("import " + m + "\n" for m in checked_modules) + "\n"
                         + "".join("#print axioms " + n + "\n" for n in AUDIT_THEOREMS))
        _, stdout, stderr = rec.run("named-axioms",
            [compiler, "-j1", "-DElab.async=false", "-DwarningAsError=true", audit.name],
            cwd=build, env=env, timeout=1800)
        check(not DIAGNOSTIC.search(stdout + stderr), "Forbidden axiom audit diagnostic")
        text = stdout.decode()
        actual_names = re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)", text)
        check(actual_names == AUDIT_THEOREMS, "Missing, repeated or unexpected named axiom report")
        axioms = {}
        for name in AUDIT_THEOREMS:
            found = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", text)
            if found:
                actual = {x.strip() for x in found.group(1).split(",") if x.strip()}
            else:
                check(re.search(r"'" + re.escape(name) + r"' does not depend on any axioms", text),
                      "Malformed axiom report")
                actual = set()
            check(actual <= {"propext", "Classical.choice", "Quot.sound"}, "Unapproved axiom")
            axioms[name] = sorted(actual)
        check_basis()
        for entry in result["objects"]:
            require_binding(build / (entry["module"] + ".olean"), entry)
        for entry in result["sources"]:
            require_binding(build / (entry["module"] + ".lean"), entry)
        import resource
        cap = result["resource_limit"]["applied_RLIMIT_AS_bytes"]
        check(resource.getrlimit(resource.RLIMIT_AS) == (cap, cap), "Child resource ceiling changed")
        result.update(status="passed_targeted_probe", named_axioms=axioms,
                      fresh_compile_count=2, fresh_kernel_count=2, audit_modules=checked_modules,
                      interpretation="RouterFinal and HeavyMesh passed strict compilation and independent kernels "
                                     "under the recorded child address-space ceiling. 54 dependency objects retain "
                                     "authenticated earlier successes. This diagnostic establishes no complete "
                                     "geometry, sparse-half donor or registered acceptance.")
    except Exception as error:
        result.update(status="failed_targeted_probe", error=type(error).__name__ + ": " + str(error),
                      failure_kind="resource_environment_failure" if result["phase"] == "resource_environment"
                      else "verification_failure")
    finally:
        result["ended_at_utc"] = utc()
        write_json(rec.root / "verdict.json", result)
        rec.index()
    if result["status"] != "passed_targeted_probe":
        print(result["error"], file=sys.stderr, flush=True)
        return 1
    print("E128_BOUNDED_HEAVY_MESH_DIAGNOSTIC_PROBE_PASSED", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())

