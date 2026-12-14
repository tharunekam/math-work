#!/usr/bin/env python3
"""Front-only diagnostic evidence; never full Fin10 or registered acceptance.

Authenticate the unchanged 54-object staging used by the component diagnostic.
Strictly compile and independently check only the six upfront modules and RouterFinal.
Audit seven exact declarations, then finish so the workflow uploads before HeavyMesh.
The existing eleven-module, geometry and full-donor verifiers remain unchanged.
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
READER_BLOB = "75deb3b5d91380597d2ad9462f584ed6d47f0632"
ROOT = "verification/erdos128/session-3kmy/"
GEOMETRY_TARGETS = ["RouterFinal", "HeavyMesh", "OriginalSparseMesh", "GeometryContracts3kmy"]
EXTRA_SOURCES = [
    {
        "bytes": 8682,
        "git_blob": "4e2b9d448ade084bb6271c63a50db8b15f502261",
        "imports": [
            "ClosedMesh"
        ],
        "module": "MeshFifteen",
        "path": "lemmas/E128Session3kmy/Exceptional/MeshFifteen.lean",
        "sha256": "cc95c02eaa9da0a308fba30d45c22b5cabe3632596702e7b3e413fdeb43808d1"
    },
    {
        "bytes": 2768,
        "git_blob": "fbfbe21ab21af5904e4de1fb511cd10d3048043e",
        "imports": [
            "Midpoint",
            "Mathlib.Analysis.Convex.StdSimplex",
            "Mathlib.Analysis.Convex.Topology"
        ],
        "module": "CoversUnion",
        "path": "lemmas/E128Session3kmy/Exceptional/CoversUnion.lean",
        "sha256": "d07687d90e6c9788660c2ca557fb080ccc3937cd186984d659012c12855d3374"
    },
    {
        "bytes": 5342,
        "git_blob": "1471af4518152eb3c6345b580615d37297e7bd71",
        "imports": [
            "OriginalSparseMesh",
            "MeshFifteen",
            "CoversUnion",
            "TenSigned"
        ],
        "module": "FifteenAssembly",
        "path": "lemmas/E128Session3kmy/Exceptional/FifteenAssembly.lean",
        "sha256": "971bd5cb822834f49a4c07126799bd2ce654beab62224357e015b5c46ffce1e3"
    },
    {
        "bytes": 15335,
        "git_blob": "54174baa96d7350e1211bd735a4ec250c4d03a22",
        "imports": [
            "Mathlib"
        ],
        "module": "W160Mask",
        "path": "lemmas/E128Session3kmy/Support/W160Mask.lean",
        "sha256": "492602662f06ffc522a258291f1d08c9c26321271801fb4239c9ccc7222d0131"
    },
    {
        "bytes": 4359,
        "git_blob": "ebd5533934c53532973a9373b319ea2e463e313f",
        "imports": [
            "Interpolation"
        ],
        "module": "SupportLift",
        "path": "lemmas/E128Session3kmy/Support/SupportLift.lean",
        "sha256": "5fda7cf5fa8bbaa9d50169a65abb4fbb8d17e4f7c1704c1ebb7a516a0d2ea5fd"
    },
    {
        "bytes": 3757,
        "git_blob": "e2d942a237534eba24c9f550b4e1995eda7c58d6",
        "imports": [
            "W160Mask",
            "SupportLift",
            "TenMeaning"
        ],
        "module": "TenSupportHom",
        "path": "lemmas/E128Session3kmy/Support/TenSupportHom.lean",
        "sha256": "6b5213376375c1034fd30e3e6d7887766bd4a8b60b0dc8ecf854a71bc3c9d653"
    },
    {
        "bytes": 2902,
        "git_blob": "92764af6b538d853c288691ddd95f3601f859483",
        "imports": [
            "TenSupportHom"
        ],
        "module": "TenSupportTable",
        "path": "lemmas/E128Session3kmy/Support/TenSupportTable.lean",
        "sha256": "1cf6c087d6efb9ecb0aa25d150e2ba2a824c5d8ac3556a64c91bbe796b991cf4"
    }
]
TARGETS = GEOMETRY_TARGETS + [entry["module"] for entry in EXTRA_SOURCES]
COMPILE_TARGETS = ["MeshFifteen", "CoversUnion", "W160Mask", "SupportLift",
                   "TenSupportHom", "TenSupportTable", "RouterFinal"]
NOT_RUN = ["HeavyMesh", "OriginalSparseMesh", "GeometryContracts3kmy", "FifteenAssembly"]
DERIVED_FROM_COMPONENT_HELPER_BLOB = "d5a096b09c77587fef4fae48c596a567a642cab6"
FROZEN_FULL_REQUEST = {
    "bytes": 111770,
    "sha256": "5b06d30a759ad385e124a3e10d6ab1160bf28b54c779c97b116c8ad9e70c584a",
    "git_blob": "a67529d1141543c9367b8d1d31f5df5af166eafb"
}
SOURCE_TREE = "152d47f6394e2304697e8acb77f9ac50963857bf"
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
EXCEPTIONAL_THEOREMS = [
    "W160MeshFifteen.signs",
    "W160MeshFifteen.excludes",
    "W160CoversUnion.closed_covers",
    "W160CoversUnion.closed_union",
    "W160CoversUnion.boundary",
    "W160FifteenAssembly.good_of_991",
    "W160FifteenAssembly.sparse_of_991"
]
AUDIT_THEOREMS = [
    "W160MeshFifteen.signs",
    "W160MeshFifteen.excludes",
    "W160CoversUnion.closed_covers",
    "W160CoversUnion.closed_union",
    "W160CoversUnion.boundary",
    "W160TenTables.mask_of_table",
    "W160RouterFinal.finish",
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
        "kind": "TARGETED_FIN10_FRONT_DIAGNOSTIC_PROBE",
        "status": "running", "started_at_utc": utc(),
        "session_id": "sess-20261214-0602-3kmy",
        "source_commit": args.source_commit,
        "github_run": os.environ.get("GITHUB_RUN_ID"),
        "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "github_sha": os.environ.get("GITHUB_SHA"),
        "registered_stock_verdict": None, "full_donor_acceptance": None,
        "scope": "54 prior successful objects; exactly seven fresh front modules and seven named "
                 "axiom audits. HeavyMesh and the three later continuation modules are not run. "
                 "The original mathematical hypotheses remain; no OriginalTenClass donor, "
                 "full donor or registered acceptance is claimed. The mandatory verifiers remain required.",
        "extra_source_reference_request": FROZEN_FULL_REQUEST,
        "targets": COMPILE_TARGETS, "not_run": NOT_RUN,
        "protected_unaccepted_targets": TARGETS,
        "stages": [], "sources": [], "objects": [],
        "probe_source": binding(Path(__file__)),
        "derived_from_component_helper_blob": DERIVED_FROM_COMPONENT_HELPER_BLOB,
        "github_workflow_ref": os.environ.get("GITHUB_WORKFLOW_REF"),
        "github_job": os.environ.get("GITHUB_JOB"),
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
        check(result["source_tree"] == SOURCE_TREE, "Changed frozen full-request source tree")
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
            check(all(not (build / (module + ".olean")).exists() for module in TARGETS),
                  "A failed or unaccepted target object was imported")
        result["inherited"] = {
            "modules": deps, "module_count": 54, "common_count": 8,
            "prior_strict_compile_count": 46, "prior_fresh_kernel_count": 54,
            "accepted_commands": accepted_commands, "copied_objects": copied,
            "scope": "Authenticated earlier successful stages, not relabelled current execution.",
        }

        check(len(EXTRA_SOURCES) == 7 and len(TARGETS) == len(set(TARGETS)) == 11,
              "Changed additional source/target coverage")
        check(len(COMPILE_TARGETS) == len(set(COMPILE_TARGETS)) == 7
              and len(NOT_RUN) == len(set(NOT_RUN)) == 4
              and set(COMPILE_TARGETS).isdisjoint(NOT_RUN)
              and set(COMPILE_TARGETS) | set(NOT_RUN) == set(TARGETS),
              "Changed front-only compilation boundary")
        check(len(AUDIT_THEOREMS) == len(set(AUDIT_THEOREMS)) == 7,
              "Changed front-only named axiom coverage")
        write_json(rec.root / "extra-source-bindings.json", {
            "reference_request": FROZEN_FULL_REQUEST,
            "source_commit": SOURCE_COMMIT, "source_tree": SOURCE_TREE,
            "modules": EXTRA_SOURCES,
        })
        for i, entry in enumerate(EXTRA_SOURCES):
            module = entry["module"]
            check(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", module) and module not in names,
                  "Nonflat or repeated additional module")
            source = committed(entry["path"], "extra-source-" + str(i).zfill(3))
            prior.require_binding(source, entry, "Frozen additional source binding")
            source_tokens(source.decode(), entry["path"])
            path = build / (module + ".lean")
            path.write_bytes(source)
            result["sources"].append({"module": module, "path": entry["path"], **binding(path)})
            names.append(module)
        check(len(names) == len(set(names)) == 65, "Changed complete probe source coverage")
        check(all(not (build / (module + ".olean")).exists() for module in TARGETS),
              "An unaccepted probe target object was imported")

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
            result["stages"].append({"kind": "fresh_kernel", "module": module,
                                      "command_index": len(rec.commands) - 1, "exit": 0})
            result["objects"].append(compiled_object)
            check_basis()
            write_json(rec.root / "progress.json", result)
        expected_front_stages = [(kind, module) for module in COMPILE_TARGETS
                                 for kind in ("strict_compile", "fresh_kernel")]
        check([(stage["kind"], stage["module"]) for stage in result["stages"]]
              == expected_front_stages, "Missing or unexpected front proof stage")
        check([entry["module"] for entry in result["objects"]] == COMPILE_TARGETS,
              "Missing or unexpected front object")
        check(all(not (build / (module + ".olean")).exists() for module in NOT_RUN),
              "An excluded continuation module was compiled or imported")
        audit_imports = deps + COMPILE_TARGETS
        check(len(audit_imports) == len(set(audit_imports)) == 61
              and set(audit_imports).isdisjoint(NOT_RUN),
              "Axiom audit crosses the front-only import boundary")
        result["audit_imports"] = audit_imports
        audit = build / "E128Fin10FrontProbeAxioms3kmy.lean"
        audit.write_text("".join("import " + m + "\n" for m in audit_imports) + "\n"
                         + "".join("#print axioms " + n + "\n" for n in AUDIT_THEOREMS))
        result["axiom_audit_source"] = binding(audit)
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
        require_binding(audit, result["axiom_audit_source"])
        check(all(not (build / (module + ".olean")).exists() for module in NOT_RUN),
              "Excluded continuation object appeared during the audit")
        result.update(status="passed_front_probe", named_axioms=axioms,
                      fresh_compile_count=7, fresh_kernel_count=7,
                      named_axiom_count=7,
                      interpretation="The seven named front modules passed strict compilation, independent kernels "
                                     "and the seven-declaration standard-axiom audit. "
                                     "54 dependency objects retain authenticated previous successes. "
                                     "HeavyMesh and the later continuation modules were not run. "
                                     "No complete fresh geometry, Fin10 donor or registered gate is established.")
    except Exception as error:
        result.update(status="failed_front_probe", error=type(error).__name__ + ": " + str(error))
    finally:
        result["ended_at_utc"] = utc()
        write_json(rec.root / "verdict.json", result)
        rec.index()
    if result["status"] != "passed_front_probe":
        print(result["error"], file=sys.stderr, flush=True)
        return 1
    print("E128_TARGETED_FIN10_FRONT_DIAGNOSTIC_PROBE_PASSED", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())


