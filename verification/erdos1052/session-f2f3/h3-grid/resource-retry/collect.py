#!/usr/bin/env python3
"""Authenticate one retry ZIP, every member, and the unchanged exact proof gates.

Derived from ced9's 6df59e4a... collector. It reads already downloaded evidence,
never executes Lean, and never reports a full H3 proof or stock verdict.
"""
import argparse
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import re
import stat
import tarfile
import zipfile

spec = importlib.util.spec_from_file_location("f2f3_retry_check", Path(__file__).with_name("check.py"))
check = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check)
require = check.require


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--request", required=True)
    p.add_argument("--input", required=True)
    p.add_argument("--api-metadata", required=True, help="Preserved GitHub API artifact metadata")
    p.add_argument("--artifact-id", type=int, required=True)
    p.add_argument("--zip", required=True, help="Already downloaded original GitHub artifact ZIP")
    p.add_argument("--expected-run-id", required=True)
    p.add_argument("--expected-attempt", required=True)
    p.add_argument("--expected-harness-commit", required=True)
    p.add_argument("--out", required=True)
    args = p.parse_args()
    r = check.request(args.request)
    manifest, modules, _ = check.load_inputs(r, args.input)
    selection = check.retry_plan(r, manifest, modules)
    require(re.fullmatch(r"[1-9][0-9]*", args.expected_run_id)
            and re.fullmatch(r"[1-9][0-9]*", args.expected_attempt)
            and re.fullmatch(r"[0-9a-f]{40}", args.expected_harness_commit),
            "explicit immutable hosted run/attempt/harness inputs required")
    metadata_raw = Path(args.api_metadata).read_bytes()
    metadata = json.loads(metadata_raw)
    artifacts = metadata["artifacts"] if isinstance(metadata, dict) else metadata
    matches = [a for a in artifacts if a["id"] == args.artifact_id]
    require(len(matches) == 1, "unique API artifact ID")
    api = matches[0]
    expected_name = f"h3-retry-f2f3-{args.expected_run_id}-{args.expected_attempt}-b0"
    require(api["name"] == expected_name and api["expired"] is False,
            "exact unexpired pilot artifact")
    require(str(api["workflow_run"]["id"]) == args.expected_run_id
            and api["workflow_run"]["head_sha"] == args.expected_harness_commit
            and api["workflow_run"]["repository_id"] == 1481102258
            and api["workflow_run"]["head_repository_id"] == 1481102258
            and api["workflow_run"]["head_branch"] == "swarm/problem-Erdos1052.erdos_1052",
            "API run/repository/branch/head binding")
    zipped = Path(args.zip)
    zip_sha256 = check.sha(zipped)
    require(re.fullmatch(r"sha256:[0-9a-f]{64}", api["digest"])
            and "sha256:" + zip_sha256 == api["digest"]
            and zipped.stat().st_size == api["size_in_bytes"], "API ZIP byte count and digest")
    with zipfile.ZipFile(zipped) as z:
        require(z.namelist() == ["block-0.tar.gz"], "single exact pilot ZIP member")
        member = z.getinfo("block-0.tar.gz")
        require(not member.is_dir() and not stat.S_ISLNK(member.external_attr >> 16),
                "ZIP member must be a regular archive")
        tar_bytes = z.read(member)
    tar_sha256 = hashlib.sha256(tar_bytes).hexdigest()
    records, native, logs, bindings, bundle_receipts = {}, {}, {}, set(), []
    shards, authenticated_toolchains = set(), set()
    # One raw archive only: no old-budget state, other shard, or other attempt can mix in.
    for raw_archive in [tar_bytes]:
        with tarfile.open(fileobj=io.BytesIO(raw_archive), mode="r:gz") as archive:
            members = archive.getmembers()
            require(len({x.name for x in members}) == len(members), "duplicate archive member")
            require(all(x.isfile() and not x.issym() and not x.islnk() for x in members), "non-file archive member")
            for member in members:
                check.safe_path(member.name)
            index = json.load(archive.extractfile("bundle-index.json"))
            require(index["session_id"] == check.SESSION and index["stock_verdict"] is None, "bundle identity")
            require(set(x.name for x in members) == set(index["files"]) | {"bundle-index.json"}, "archive member set")
            b = index["binding"]
            require(b["request_sha256"] == check.sha(args.request) and b["manifest_sha256"] == r["manifest_sha256"]
                    and b["source_commit"] == r["source_commit"] and b["mode"] == "failed-row-memory-pilot"
                    and b["original_mode"] == r["mode"] and b["source_session_id"] == check.SOURCE_SESSION,
                    "bundle pins")
            require(b["selection_sha256"] == check.sha(check.HERE / "selection.json")
                    and b["launch_sha256"] == check.sha(check.HERE / "launch.json")
                    and b["resource_policy"] == check.RESOURCE_POLICY and b["selected_indices"] == [539]
                    and b["original_failure_archive_sha256"] == selection["rows"][0]["prior_archive"]["sha256"],
                    "exact retry selection, launch, policy, and prior failure")
            require(str(b["github_run_id"]) == args.expected_run_id
                    and str(b["github_run_attempt"]) == args.expected_attempt
                    and b["github_harness_commit"] == args.expected_harness_commit,
                    "native/API/caller run identity")
            require(check.LEAN_COMMIT in b["lean_version"] and b["harness_sha256"] == check.sha(check.__file__), "compiler/harness pin")
            bindings.add((b.get("github_run_id"), b.get("github_run_attempt"), b["harness_sha256"]))
            shard = b["shard"]
            require(shard == 0 and index["block"] == 0, "single pilot shard and block")
            shards.add(shard)
            selected = check.selection(r, len(manifest["rows"]), shard)
            require(index["requested_row_indices"] == selected[index["block"] * 10:(index["block"] + 1) * 10], "block coverage")
            require(set(index["accepted_row_indices"]) <= {539}, "no unrelated accepted row")
            for name in ("check.py", "request.json", "selection.json", "launch.json", "install-lean.sh",
                         "evidence/original-s11-block-3.tar.gz"):
                require(index["files"]["inputs/" + name]["sha256"] == check.sha(check.HERE / name),
                        "archived immutable retry input: " + name)
            archived_launch = json.load(archive.extractfile("inputs/launch.json"))
            require(archived_launch["enabled"] is True, "producer launch must have been explicitly enabled")
            host = json.load(archive.extractfile("host-environment.json"))
            require(index["files"]["host-environment.json"]["sha256"] == b["host_environment_sha256"],
                    "host snapshot binding")
            require(host["resource_policy"] == check.RESOURCE_POLICY and host["capacity_ok"] is True
                    and host["platform"] == "Linux" and host["machine"] == "x86_64",
                    "actual Linux x64 host and capacity policy")
            mem = {x[1]: int(x[2]) * 1024 for x in re.finditer(
                r"^(MemTotal|MemAvailable):\s+(\d+) kB$", host["files"]["/proc/meminfo"], re.M)}
            require(host["memtotal_bytes"] == mem["MemTotal"]
                    and host["memavailable_bytes"] == mem["MemAvailable"], "raw host memory facts")
            available = [mem["MemAvailable"]]
            for name, value in host["files"].items():
                for max_name, usage_name in (("memory.max", "memory.current"),
                                              ("memory.limit_in_bytes", "memory.usage_in_bytes")):
                    if name.endswith("/" + max_name) and value.strip() != "max":
                        usage = name[:-len(max_name)] + usage_name
                        require(usage in host["files"], "cgroup usage accompanies finite limit")
                        available.append(max(0, int(value.strip()) - int(host["files"][usage].strip())))
            required_bytes = (check.RSS_LIMIT_MIB + check.RESOURCE_POLICY["host_headroom_mib"]) * 1024 * 1024
            require(host["effective_available_bytes"] == min(available)
                    and host["required_available_bytes"] == required_bytes
                    and min(available) >= required_bytes, "derived pre-proof capacity gate")
            require("/proc/self/cgroup" in host["files"], "recorded cgroup membership")
            after = json.load(archive.extractfile("host-after-block.json"))
            require(after["resource_policy"] == check.RESOURCE_POLICY, "post-block resource snapshot")
            state = json.load(archive.extractfile("state.json"))
            require(state["binding"] == b and set(state["rows"]) == {"539"}, "exact one-row state")
            for name, meta in index["files"].items():
                member = archive.getmember(name)
                require(member.size == meta["size"], "member size: " + name)
                with archive.extractfile(member) as stream:
                    require(hashlib.file_digest(stream, "sha256").hexdigest() == meta["sha256"], "member digest: " + name)
                if name.startswith("native/"):
                    key = shard, name[7:]
                    require(key not in native or native[key] == meta["sha256"], "native object changed across blocks")
                    native[key] = meta["sha256"]
                elif name.startswith(("modules/", "rows/")) and name.endswith(".json"):
                    record = json.load(archive.extractfile(name))
                    key = shard, name
                    # A failed partial receipt can be superseded only by an actually complete receipt.
                    if record.get("verified") or key not in records:
                        records[key] = record
                elif name.startswith("logs/"):
                    key = shard, name
                    data = archive.extractfile(name).read()
                    require(key not in logs or logs[key] == data, "command log changed across blocks")
                    logs[key] = data
                elif name == "toolchain.json":
                    toolchain = json.load(archive.extractfile(name))
                    require(toolchain["verified_archive_sha256"] == check.LEAN_ARCHIVE_SHA256, "release archive pin")
                    require(toolchain["lean_version"] == b["lean_version"], "release compiler version")
                    authenticated_toolchains.add(shard)
            require(records[0, "rows/ordinary-334-12113.json"] == state["rows"]["539"],
                    "row receipt/state agreement")
            require(index["accepted_row_indices"] == ([539] if state["rows"]["539"].get("verified") else []),
                    "block acceptance agrees with row state")
            bundle_receipts.append({"zip_path": str(zipped), "sha256": tar_sha256, "shard": shard,
                                    "block": index["block"], "members": len(members)})
    require(len(bindings) == 1, "do not mix separate workflow runs or attempts")
    run_id, attempt, _ = next(iter(bindings))
    require(run_id and attempt and re.fullmatch(r"[1-9][0-9]*", str(run_id))
            and re.fullmatch(r"[1-9][0-9]*", str(attempt)), "missing hosted run identity")
    require(shards == authenticated_toolchains == {0}, "missing authenticated release receipt")

    def command(shard, label, expected, embedded):
        row = json.loads(logs[shard, "logs/" + label + ".json"])
        require(row == embedded and row["argv"] == expected, "command identity: " + label)
        require(row["exit_code"] == 0 and not row["timed_out"] and not row["memory_limit_hit"]
                and row["lean_heap_mib"] == (check.LEAN_HEAP_MIB if expected[0] == "lean" else None)
                and row["rss_limit_mib"] == check.RSS_LIMIT_MIB
                and row["rss_limit_kib"] == check.RSS_LIMIT_MIB * 1024
                and row["rss_poll_seconds"] == 0.05 and row["LEAN_NUM_THREADS"] == "1"
                and 1 <= row["timeout_seconds"] <= check.RESOURCE_POLICY["command_timeout_seconds"],
                "unchanged command/time/thread gates and fixed retry resource limits")
        out, err = logs[shard, "logs/" + label + ".stdout"], logs[shard, "logs/" + label + ".stderr"]
        require(hashlib.sha256(out).hexdigest() == row["stdout_sha256"]
                and hashlib.sha256(err).hexdigest() == row["stderr_sha256"], "command streams")
        require(b"sorryAx" not in out + err, "forbidden axiom")
        return out.decode(), err.decode()

    verified_modules = set()

    def verify_module(shard, name):
        key = shard, name
        if key in verified_modules:
            return
        entry = modules[name]
        rec = records[shard, "modules/" + name + ".json"]
        require(rec["verified"] and rec["source_sha256"] == entry["sha256"], "module receipt")
        rel = name.replace(".", "/")
        require(native[shard, rel + ".lean"] == entry["sha256"], "native source identity")
        require(rel + ".olean" in rec["native_files"], "missing compiled module")
        for filename, digest in rec["native_files"].items():
            require(native[shard, filename] == digest, "native member identity")
        require(set(rec["dependencies"]) == {x for x in entry["imports"] if x in modules}, "module dependency set")
        for dependency, facets in rec["dependencies"].items():
            verify_module(shard, dependency)
            require(facets == records[shard, "modules/" + dependency + ".json"]["native_files"], "dependency facets")
        require(len(rec["commands"]) == 2, "module must compile and independently replay")
        out, _ = command(shard, name + ".compile", ["lean", "-j1", f"-M{check.LEAN_HEAP_MIB}", "-s65536", "--json",
            "-DElab.async=false", "-DwarningAsError=true", "-o", rel + ".olean", rel + ".lean"], rec["commands"][0])
        require(not any(json.loads(x).get("severity") in ("error", "warning") for x in out.splitlines() if x.strip()), "module diagnostics")
        out, err = command(shard, name + ".kernel", ["leanchecker", "-v", name], rec["commands"][1])
        require("replaying " + name in out + err, "independent replay marker")
        verified_modules.add(key)

    accepted, failures = [], []
    expected = selection["requested_row_indices"]
    for index in expected:
        row = manifest["rows"][index]
        shard = 0
        try:
            rec = records[shard, "rows/" + row["id"] + ".json"]
            require(rec["index"] == index and rec["row"] == row and rec["verified"], "row was not accepted")
            verify_module(shard, row["module"])
            audit = "Ced9Audit" + str(index)
            guard = audit + ".bound"
            expected_type = f"WitegNumericInstructions.test .{row['mode']} {row['base']} {row['certificate']} = true"
            source = (f"import {row['module']}\n\nnamespace {audit}\n"
                      f"theorem bound : {expected_type} := @{row['theorem']}\nend {audit}\n"
                      f"#print axioms {row['theorem']}\n#print axioms {guard}\n")
            source_hash = hashlib.sha256(source.encode()).hexdigest()
            require(source_hash == rec["guard_source_sha256"] == native[shard, audit + ".lean"], "exact guard source")
            require(rec["guard_object_sha256"] == native[shard, audit + ".olean"], "guard native object")
            out, _ = command(shard, audit + ".compile", ["lean", "-j1", f"-M{check.LEAN_HEAP_MIB}", "--json",
                "-DElab.async=false", "-DwarningAsError=true", "-o", audit + ".olean", audit + ".lean"], rec["compile"])
            messages = [json.loads(x) for x in out.splitlines() if x.strip()]
            require(not any(x.get("severity") in ("error", "warning") for x in messages), "guard diagnostics")
            for name in (row["theorem"], guard):
                reports = [" ".join(x.get("data", "").split()) for x in messages
                           if x.get("severity") == "information" and x.get("data", "").startswith("'" + name + "' ")]
                require(len(reports) == 1 and rec["axioms"][name] == reports[0], "named axiom report")
                report = reports[0]
                if report != "'" + name + "' does not depend on any axioms":
                    match = re.fullmatch("'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", report)
                    require(match and set(match[1].split(", ")) <= check.ALLOWED_AXIOMS, "unapproved axiom")
            out, err = command(shard, audit + ".kernel", ["leanchecker", "-v", audit], rec["kernel"])
            require("replaying " + audit in out + err, "exact guard independent replay")
            accepted.append(index)
        except (KeyError, RuntimeError) as error:
            failures.append({"index": index, "row_id": row["id"], "reason": str(error)})
    summary = {"schema_version": 1, "session_id": check.SESSION, "source_commit": r["source_commit"],
               "manifest_sha256": r["manifest_sha256"], "mode": "failed-row-memory-pilot", "requested_indices": expected,
               "resource_policy": check.RESOURCE_POLICY,
               "selection_sha256": check.sha(check.HERE / "selection.json"),
               "launch_sha256": check.sha(check.HERE / "launch.json"),
               "driver_sha256": check.sha(check.__file__), "collector_sha256": check.sha(__file__),
               "host_environment_sha256": b["host_environment_sha256"],
               "api_metadata_sha256": hashlib.sha256(metadata_raw).hexdigest(),
               "artifact_id": api["id"], "artifact_name": api["name"],
               "zip_sha256": zip_sha256, "zip_bytes": zipped.stat().st_size,
               "raw_archive_sha256": tar_sha256, "raw_archive_bytes": len(tar_bytes),
               "run_id": args.expected_run_id, "run_attempt": args.expected_attempt,
               "harness_commit": args.expected_harness_commit,
               "authenticated_indices": accepted, "failures": failures, "complete_for_requested_scope": accepted == expected,
               "all_packet_cells_authenticated": len(accepted) == len(manifest["rows"]),
               "independently_replayed_module_count": len(verified_modules), "bundles": bundle_receipts,
               "stock_verdict": None, "whole_H3_proved": False,
               "provenance": "API-digest-bound-hosted-pilot; original failure retained",
               "verification_scope": "artifact/receipt authentication only; no new Lean execution"}
    check.save(args.out, summary)
    print(json.dumps(summary, indent=2))
    return 0 if summary["complete_for_requested_scope"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
