#!/usr/bin/env python3
"""Targeted diagnostic continuation, never full Fin10 or registered acceptance.

Import exactly 54 authenticated successful objects from one failed geometry run.
Compile and independently kernel-check the four remaining geometry modules only.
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

SOURCE_COMMIT = "3ee800ea1078dc48b6f875d5cd2d76762d418b7b"
READER_BLOB = "75deb3b5d91380597d2ad9462f584ed6d47f0632"
ROOT = "verification/erdos128/session-3kmy/"
TARGETS = ["RouterFinal", "HeavyMesh", "OriginalSparseMesh", "GeometryContracts3kmy"]
ROUTER = {
    "bytes": 2885,
    "sha256": "ce4dca4c53a945a0cfa56618634b54540582885a3e280bae72a592e2035d41d7",
    "git_blob": "4ef80b468ff90478d828284a422d3ec8d54c911b",
}
THEOREMS = [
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


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repository", required=True)
    ap.add_argument("--source-commit", required=True)
    ap.add_argument("--runtime", required=True)
    ap.add_argument("--output", required=True)
    args = ap.parse_args()
    repo = Path(args.repository).resolve()
    runtime_path = Path(args.runtime).resolve()
    rec = Recorder(args.output)
    build = rec.root / "objects"
    build.mkdir()
    result = {
        "schema_version": 1,
        "kind": "TARGETED_GEOMETRY_CONTINUATION_PROBE",
        "status": "running", "started_at_utc": utc(),
        "session_id": "sess-20261214-0602-3kmy",
        "source_commit": args.source_commit,
        "github_run": os.environ.get("GITHUB_RUN_ID"),
        "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "github_sha": os.environ.get("GITHUB_SHA"),
        "registered_stock_verdict": None, "full_donor_acceptance": None,
        "scope": "54 prior successful objects; four fresh geometry modules; seven named axiom audits. "
                 "All 1006 Good premises remain. Full mandatory verifier remains required.",
        "targets": TARGETS, "stages": [], "sources": [], "objects": [],
        "probe_source": binding(Path(__file__)),
    }
    try:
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
        check(old_request["theorems"] == THEOREMS, "Original named theorem set changed")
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
        manifest_raw = committed(ROOT + "geometry/source-manifest.json", "source-manifest")
        (rec.root / "source-manifest.json").write_bytes(manifest_raw)
        manifest = json.loads(manifest_raw)
        result["source_manifest"] = binding(rec.root / "source-manifest.json")
        check(manifest["kind"] == old_request["kind"]
              and manifest["repair_scope"] == old_request["repair_scope"]
              and manifest["theorems"] == THEOREMS, "Changed geometry scope")
        old_entries = old_request["modules"] + [old_request["contract"]]
        entries = manifest["modules"] + [manifest["contract"]]
        names = [x["module"] for x in entries]
        check(len(names) == 58 and len(set(names)) == 58
              and names == [x["module"] for x in old_entries]
              and names[-4:] == TARGETS, "Changed complete source module set/order")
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
            check(all(not (build / (module + ".olean")).exists() for module in TARGETS),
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

        for module in TARGETS:
            src, obj = build / (module + ".lean"), build / (module + ".olean")
            _, stdout, stderr = rec.run("compile-" + module,
                [compiler, "-j1", "-DElab.async=false", "-DwarningAsError=true", "-o", obj.name, src.name],
                cwd=build, env=env, timeout=1800)
            check(not DIAGNOSTIC.search(stdout + stderr) and obj.is_file() and obj.stat().st_size > 0,
                  "Forbidden compile diagnostic or absent object: " + module)
            result["stages"].append({"kind": "strict_compile", "module": module,
                                      "command_index": len(rec.commands) - 1, "exit": 0})
            result["objects"].append({"module": module, **binding(obj)})
            _, stdout, stderr = rec.run("kernel-" + module, [checker, "--verbose", module],
                                       cwd=build, env=env, timeout=1800)
            check(not KERNEL_BAD.search(stdout + stderr), "Forbidden kernel diagnostic: " + module)
            result["stages"].append({"kind": "fresh_kernel", "module": module,
                                      "command_index": len(rec.commands) - 1, "exit": 0})
            check_basis()
            write_json(rec.root / "progress.json", result)
        audit = build / "E128GeometryProbeAxioms3kmy.lean"
        audit.write_text("".join("import " + m + "\n" for m in names) + "\n"
                         + "".join("#print axioms " + n + "\n" for n in THEOREMS))
        _, stdout, stderr = rec.run("named-axioms",
            [compiler, "-j1", "-DElab.async=false", "-DwarningAsError=true", audit.name],
            cwd=build, env=env, timeout=1800)
        check(not DIAGNOSTIC.search(stdout + stderr), "Forbidden axiom audit diagnostic")
        text = stdout.decode()
        actual_names = re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)", text)
        check(actual_names == THEOREMS, "Missing, repeated or unexpected named axiom report")
        axioms = {}
        for name in THEOREMS:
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
        result.update(status="passed_targeted_probe", named_axioms=axioms,
                      fresh_compile_count=4, fresh_kernel_count=4,
                      interpretation="Four continuation modules passed strict compilation and independent kernels. "
                                     "54 dependency objects retain authenticated previous successes. "
                                     "This diagnostic probe is not a complete fresh geometry or full donor gate.")
    except Exception as error:
        result.update(status="failed_targeted_probe", error=type(error).__name__ + ": " + str(error))
    finally:
        result["ended_at_utc"] = utc()
        write_json(rec.root / "verdict.json", result)
        rec.index()
    if result["status"] != "passed_targeted_probe":
        print(result["error"], file=sys.stderr, flush=True)
        return 1
    print("E128_TARGETED_GEOMETRY_CONTINUATION_PROBE_PASSED", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())

