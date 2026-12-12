#!/usr/bin/env python3
"""Authenticate checkpoint members, commands, native objects and exact cell coverage."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import tarfile

spec = importlib.util.spec_from_file_location("ced9_check", Path(__file__).with_name("check.py"))
check = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check)
require = check.require


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--request", required=True)
    p.add_argument("--input", required=True)
    p.add_argument("--artifacts", required=True, help="Directory containing downloaded block-*.tar.gz files")
    p.add_argument("--out", required=True)
    p.add_argument("--allow-local-smoke", action="store_true", help="Allow local test receipts without a hosted run or downloaded-release receipt")
    args = p.parse_args()
    r = check.request(args.request)
    manifest, modules, _ = check.load_inputs(r, args.input)
    bundles = sorted(Path(args.artifacts).rglob("block-*.tar.gz"))
    require(bundles, "no checkpoint bundles")
    records, native, logs, bindings, bundle_receipts = {}, {}, {}, set(), []
    shards, authenticated_toolchains = set(), set()
    for path in bundles:
        with tarfile.open(path, "r:gz") as archive:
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
                    and b["source_commit"] == r["source_commit"] and b["mode"] == r["mode"], "bundle pins")
            require(check.LEAN_COMMIT in b["lean_version"] and b["harness_sha256"] == check.sha(check.__file__), "compiler/harness pin")
            bindings.add((b.get("github_run_id"), b.get("github_run_attempt"), b["harness_sha256"]))
            shard = b["shard"]
            shards.add(shard)
            selected = check.selection(r, len(manifest["rows"]), shard)
            require(index["requested_row_indices"] == selected[index["block"] * 10:(index["block"] + 1) * 10], "block coverage")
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
            bundle_receipts.append({"path": str(path), "sha256": check.sha(path), "shard": shard,
                                    "block": index["block"], "members": len(members)})
    require(len(bindings) == 1, "do not mix separate workflow runs or attempts")
    run_id, attempt, _ = next(iter(bindings))
    if not args.allow_local_smoke:
        require(run_id and attempt and re.fullmatch(r"[1-9][0-9]*", str(run_id))
                and re.fullmatch(r"[1-9][0-9]*", str(attempt)), "missing hosted run identity")
        require(shards == authenticated_toolchains, "missing authenticated release receipt")

    def command(shard, label, expected, embedded):
        row = json.loads(logs[shard, "logs/" + label + ".json"])
        require(row == embedded and row["argv"] == expected, "command identity: " + label)
        require(row["exit_code"] == 0 and not row["timed_out"] and not row["memory_limit_hit"]
                and row["memory_mib"] == 3500 and row["rss_limit_kib"] == 3500 * 1024, "command result")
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
        out, _ = command(shard, name + ".compile", ["lean", "-j1", "-M3500", "-s65536", "--json",
            "-DElab.async=false", "-DwarningAsError=true", "-o", rel + ".olean", rel + ".lean"], rec["commands"][0])
        require(not any(json.loads(x).get("severity") in ("error", "warning") for x in out.splitlines() if x.strip()), "module diagnostics")
        out, err = command(shard, name + ".kernel", ["leanchecker", "-v", name], rec["commands"][1])
        require("replaying " + name in out + err, "independent replay marker")
        verified_modules.add(key)

    accepted, failures = [], []
    expected = list(range(min(4, len(manifest["rows"])))) if r["mode"] == "pilot" else list(range(len(manifest["rows"])))
    for index in expected:
        row = manifest["rows"][index]
        shard = index if r["mode"] == "pilot" else index % r["shards"]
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
            out, _ = command(shard, audit + ".compile", ["lean", "-j1", "-M3500", "--json",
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
               "manifest_sha256": r["manifest_sha256"], "mode": r["mode"], "requested_indices": expected,
               "authenticated_indices": accepted, "failures": failures, "complete_for_requested_scope": accepted == expected,
               "all_packet_cells_authenticated": len(accepted) == len(manifest["rows"]),
               "independently_replayed_module_count": len(verified_modules), "bundles": bundle_receipts,
               "stock_verdict": None, "whole_H3_proved": False,
               "provenance": "local-smoke" if args.allow_local_smoke else "hosted-pinned-release"}
    check.save(args.out, summary)
    print(json.dumps(summary, indent=2))
    return 0 if summary["complete_for_requested_scope"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
