#!/usr/bin/env python3
"""Authenticate the exact completed E1191 late forward-window research gate; no stock/root verdict.

All native objects are hashed from the original ZIP without extraction. This is
offline evidence authentication, not a Lean execution or imported-closure replay.
Usage: python3 authenticate_complete.py PACKET_DIRECTORY OUTPUT_JSON
"""
import ast
import datetime
import hashlib
import importlib.util
import json
import re
import stat
import subprocess
import sys
import zipfile
from pathlib import Path, PurePosixPath

sys.dont_write_bytecode = True
HEAD = "6479dca267eaded461a480802720764b13179a4f"
RUN = 48922116306
JOB = 150463599225
ARTIFACT = 16594357010
ZIP_BYTES = 3196701
ZIP_SHA = "79ecf512de28fb4aadfe94e55392a93c0f24ab9776d7a5b138d3514893a96da4"
MANIFEST_SHA = "522cf2af4848a40a2eb083050c28c7cf4ce8a3da1e95f200dd758634738506c4"
ACCEPTED_MANIFEST_SHA = "a9330f14e3dab942e8a44e09fa37f6f949881170f535d90ce4639c7a672a57c6"
ACCEPTED_DRIVER_SHA = "adba203cf4c2928b1ee95d10930ee3d9ef5636d76d9e325290a7d6ceb5874235"
WORKFLOW_SHA = "98126caf6fd81fd1d141556c6626b25e6ed0f5c139463e8b381a5cc461cc8ab3"
CONTRACT_SHA = "ddcf23a41fde28418e85d23706e3358d9641b5637a8c1f8e574b3b70a67a2ba1"
DRIVER_SHA = "554d9b1eeee94d7afcc842b4e20cce905457923b919d8dd4ced79b12fdf1245f"
INVENTORY_SHA = "915994d8c5e08c0b931cdcb57c721889d5a9038e71afe571135ad20670532a7b"
PROVENANCE_SHA = "f16ed683e84d7946c00dc514276c243f1b1e4ebe42ec49e6ceb90737c5b2b57c"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = ["EndpointTriangle", "DyadicMass", "EndpointScale",
           "lemmas.EndpointGapInvolution3727", "lemmas.AssignedHorizonWeightCCA8",
           "lemmas.AssignedProxyWeightCCA8", "LowAnnularWeightBridge0366",
           "W96WeightInput", "CodeEnergy", "UniformCounts",
           "AnnularUpperShell0366", "AnnularUpperMass0366", "ExpectedTypes",
           "LateForwardWindow", "ForwardExpectedTypes"]


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def streamed(stream):
    h = hashlib.sha256()
    size = 0
    while data := stream.read(1024 * 1024):
        h.update(data)
        size += len(data)
    return size, h.hexdigest()


def reports(messages, filename, expected):
    need(len(messages) == len(expected), "exact diagnostic count: " + filename)
    found = []
    for message, target in zip(messages, expected):
        name = target["name"]
        need(message["severity"] == "information", "strict diagnostic severity")
        need(tuple(Path(message["fileName"]).parts[-len(Path(filename).parts):]) ==
             tuple(Path(filename).parts), "diagnostic source path")
        need(message["pos"] == {"line": target["line"], "column": target["column"]},
             "diagnostic source position: " + name)
        text = " ".join(message["data"].split())
        if text == "'" + name + "' does not depend on any axioms":
            axioms = []
        else:
            match = re.fullmatch("'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", text)
            need(match is not None, "exact named axiom report: " + name)
            axioms = [v.strip() for v in match[1].split(",") if v.strip()]
        need(set(axioms) <= ALLOWED, "nonstandard axiom: " + name)
        found.append({"name": name, "axioms": axioms, "report": text,
                      "line": target["line"], "column": target["column"]})
    return found


def main(packet, output):
    packet, output = Path(packet).resolve(), Path(output).resolve()
    root = Path(__file__).resolve().parents[4]
    expected_dir = Path(__file__).resolve().parent
    need(isinstance(ARTIFACT, int) and isinstance(ZIP_BYTES, int) and isinstance(ZIP_SHA, str) and
         re.fullmatch(r"[0-9a-f]{64}", ZIP_SHA), "actual completed artifact identity is required")
    load = lambda name: json.loads((packet / name).read_bytes())
    run, jobs, artifacts = load("run.json"), load("jobs.json"), load("artifacts.json")
    need(run["id"] == RUN and run["head_sha"] == HEAD and run["run_attempt"] == 1,
         "exact run identity")
    need(run["status"] == "completed" and run["conclusion"] == "success", "successful run status")
    need(run["path"] == ".github/workflows/e1191-late-forward-a0bd.yml", "original workflow")
    need(run["repository"]["full_name"] == "tharunekam/math-work", "repository identity")
    need(jobs["total_count"] == len(jobs["jobs"]) == 1, "one exact job")
    job = jobs["jobs"][0]
    need(job["id"] == JOB and job["run_id"] == RUN and job["head_sha"] == HEAD and
         job["run_attempt"] == 1 and job["status"] == "completed" and job["conclusion"] == "success",
         "job identity/status")
    need([s["number"] for s in job["steps"] if s["conclusion"] != "success"] == [] and
         all(s["status"] == "completed" for s in job["steps"]), "every actual job step succeeded")
    need(artifacts["total_count"] == len(artifacts["artifacts"]) == 1, "one artifact")
    artifact = artifacts["artifacts"][0]
    need(artifact["id"] == ARTIFACT and artifact["size_in_bytes"] == ZIP_BYTES and
         artifact["digest"] == "sha256:" + ZIP_SHA and artifact["expired"] is False,
         "artifact metadata")
    need(artifact["workflow_run"]["id"] == RUN and artifact["workflow_run"]["head_sha"] == HEAD and
         artifact["name"] == "e1191-late-forward-a0bd-" + str(RUN) + "-1",
         "artifact run and exact workflow name binding")
    archive = packet / "artifact.zip"
    with archive.open("rb") as stream:
        need(streamed(stream) == (ZIP_BYTES, ZIP_SHA), "actual original ZIP bytes")
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        need(len(names) == len(set(names)) == 227 and z.testzip() is None, "ZIP CRC/unique members")
        for info in z.infolist():
            p = PurePosixPath(info.filename)
            need(not p.is_absolute() and ".." not in p.parts and str(p) == info.filename and
                 "\\" not in info.filename and not info.is_dir() and not info.flag_bits & 1,
                 "unsafe or encrypted member")
            need(stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG), "nonregular member")
        j = lambda name: json.loads(z.read(name))
        members = j("artifact-manifest.json")["files"]
        need(len(members) == 226 and len({r["path"] for r in members}) == 226 and
             {r["path"] for r in members} == set(names) - {"artifact-manifest.json"}, "whole ZIP coverage")
        for row in members:
            with z.open(row["path"]) as stream:
                need(streamed(stream) == (row["bytes"], row["sha256"]), "member bytes: " + row["path"])
        for name, expected in [("source-bindings.json", MANIFEST_SHA), ("check.py", DRIVER_SHA),
                               ("source_inventory.py", INVENTORY_SHA), ("dependency-provenance.json", PROVENANCE_SHA),
                               ("accepted-source-bindings.json", ACCEPTED_MANIFEST_SHA)]:
            need(digest(z.read(name)) == expected and z.read(name) == (expected_dir / name).read_bytes(),
                 "frozen original control: " + name)
        manifest, auth, results = j("source-bindings.json"), j("source-authentication.json"), j("module-results.json")
        need([r["module"] for r in manifest["sources"]] == MODULES, "15 exact stage modules")
        need([r["module"] for r in auth["sources"]] == MODULES and
             auth["audit_names"] == manifest["audit_names"], "complete source authentication inventory")
        need(auth["harness_commit"] == HEAD and auth["driver_sha256"] == DRIVER_SHA and
             auth["manifest_sha256"] == MANIFEST_SHA and auth["inventory_sha256"] == INVENTORY_SHA,
             "source authentication provenance")
        need(auth["baseline_commit"] == manifest["baseline_commit"] == "f1741d46df71efeb21c63c00227de8857a11f7b3",
             "immutable dependency baseline")
        need(manifest["expected_dependency_modules"] == 10 and manifest["expected_accepted_dependency_modules"] == 13 and manifest["expected_target_modules"] == 15 and
             manifest["expected_generated_public_reports"] == 112 and manifest["expected_original_compile_reports"] == 18 and
             manifest["expected_setup_and_proof_command_count"] == 49, "complete gate counts")
        need(manifest["registered_H2_proved"] is False and manifest["root_proved"] is False and
             manifest["stock_verdict"] is None and results["status"] == "ACCEPTED_RESEARCH", "research-only scope")
        need(digest((expected_dir / "source_inventory.py").read_bytes()) == INVENTORY_SHA, "inventory implementation")
        spec = importlib.util.spec_from_file_location("frozen_e1191_inventory", expected_dir / "source_inventory.py")
        inventory = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(inventory)
        accepted = j("accepted-source-bindings.json")
        need(manifest["sources"][:13] == accepted["sources"] and
             {m: manifest["audit_names"][m] for m in MODULES[:13]} == accepted["audit_names"],
             "all thirteen previously accepted sources and public audits remain unchanged")
        need(auth["accepted_baseline"] == manifest["accepted_baseline"] and
             auth["accepted_baseline"]["source_commit"] == "f97bf45925a40b2e9cd65ce792701ee0a660d687" and
             auth["accepted_baseline"]["manifest_sha256"] == ACCEPTED_MANIFEST_SHA,
             "accepted source identity binding")
        workflow = subprocess.check_output(["git", "-C", str(root), "show",
            HEAD + ":.github/workflows/e1191-late-forward-a0bd.yml"])
        need(digest(workflow) == WORKFLOW_SHA and workflow == (expected_dir / "prepared-workflow.yml").read_bytes(),
             "exact reviewed active workflow")
        paths = [r["candidate_path"] for r in manifest["sources"]]
        trees = subprocess.check_output(["git", "-C", str(root), "ls-tree", "-r", HEAD, "--", *paths], text=True)
        tree_blobs = {line.split("\t", 1)[1]: line.split()[2] for line in trees.splitlines()}
        need(set(tree_blobs) == set(paths), "all exact original source paths")
        source_rows = []
        for row, bound in zip(manifest["sources"], auth["sources"]):
            data = z.read("sources/" + row["stage_path"])
            need(len(data) == row["candidate_bytes"] and digest(data) == row["candidate_sha256"] and
                 blob(data) == tree_blobs[row["candidate_path"]], "actual original source: " + row["module"])
            need(inventory.inventory(data.decode()) == row["inventory"], "complete source inventory")
            need(all(bound[k] == v for k, v in row.items()), "manifest/auth row binding")
            source_rows.append({"module": row["module"], "path": row["candidate_path"],
                                "bytes": len(data), "sha256": digest(data), "git_blob": blob(data)})
        commands = j("commands.json")
        expected_names = ["runtime-download", "runtime-extract", "runtime-version", "mathlib-cache"]
        expected_names += [m.replace(".", "_") + suffix for m in MODULES for suffix in ["-compile", "-axioms", "-kernel"]]
        need(len(commands) == 49 and [c["name"] for c in commands] == expected_names, "all 49 actual commands")
        need([c["exit_code"] for c in commands] == [0] * 49, "all 49 actual commands succeeded")
        for c in commands:
            for suffix in ["stdout", "stderr", "resources"]:
                need(digest(z.read(c["name"] + "." + suffix)) == c[suffix + "_sha256"], "actual command stream")
            need(c["seconds"] >= 0, "command duration")
            expected = ["/usr/bin/time", "-v", "-o", "/home/runner/work/math-work/math-work/result/" + c["name"] + ".resources",
                        "timeout", "--kill-after=30s", str(c["timeout_seconds"]) + "s", *c["argv"]]
            need(c["executed_argv"] == expected, "time/timeout invocation")
        runtime = "/home/runner/work/_temp/e1191-late-forward-a0bd-runtime"
        archive_path = runtime + "/lean-4.33.1-linux.tar.zst"
        need(commands[0]["argv"] == ["curl", "--fail", "--location", "--retry", "3", "--output", archive_path,
             "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"] and
             commands[1]["argv"] == ["tar", "--zstd", "-xf", archive_path, "-C", runtime] and
             commands[2]["argv"] == ["lean", "--version"] and commands[3]["argv"] == ["lake", "exe", "cache", "get"],
             "all four exact runtime/cache commands")
        need([c["timeout_seconds"] for c in commands[:4]] == [1200, 300, 60, 2400], "setup deadlines")
        for c in commands[4:]:
            name, suffix = c["name"].rsplit("-", 1)
            module = next(m for m in MODULES if m.replace(".", "_") == name)
            rel = module.replace(".", "/") + ".lean"
            strict = ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json"]
            expected = strict + ["-o", rel.removesuffix(".lean") + ".olean", rel] if suffix == "compile" else \
                strict + ["Audit_" + name + ".lean"] if suffix == "axioms" else ["leanchecker", "-v", module]
            need(c["argv"] == expected and c["timeout_seconds"] == (300 if suffix == "axioms" else 1200), "exact proof command")
            need(c["cwd"] == "/home/runner/work/math-work/math-work/stage" and c["LEAN_PATH"].endswith(":" + c["cwd"]),
                 "actual module environment")
        need([r["module"] for r in results["modules"]] == MODULES, "all 15 completed module gates")
        all_reports, objects = [], []
        for row, bound, result in zip(manifest["sources"], auth["sources"], results["modules"]):
            module = row["module"]
            slug = module.replace(".", "_")
            need(result["status"] == "ACCEPTED_RESEARCH" and result["source_sha256"] == row["candidate_sha256"] and
                 result["warnings"] == 0 and result["strict_warning_check"] is True and
                 result["synchronous_elaboration"] is True and result["independent_kernel"] is True, "completed actual module gate")
            for suffix in ["compile", "axioms", "kernel"]:
                need(z.read(slug + "-" + suffix + ".stderr") == b"", "clean stderr")
            messages = lambda suffix: [json.loads(s) for s in z.read(slug + "-" + suffix + ".stdout").decode().splitlines() if s.strip()]
            original = reports(messages("compile"), row["stage_path"], row["inventory"]["original_prints"])
            audit = z.read("audits/Audit_" + slug + ".lean")
            public = [d["name"] for d in row["inventory"]["public_declarations"]]
            expected_audit = "import " + module + "\n\n" + "\n".join("#print axioms " + name for name in public) + "\n"
            need(audit == expected_audit.encode() and digest(audit) == bound["audit_source_sha256"], "exact generated audit source")
            targets = [{"name": name, "line": i + 3, "column": 0} for i, name in enumerate(public)]
            generated = reports(messages("axioms"), "Audit_" + slug + ".lean", targets)
            need(original == result["original_compile_axioms"] and generated == result["axioms"], "parsed axiom receipt")
            need("replaying " + module in z.read(slug + "-kernel.stdout").decode().splitlines(), "native replay marker")
            expected_objects = {"objects/" + row["stage_path"].removesuffix(".lean") + ".olean"}
            if row["native_module_companions_expected"]:
                expected_objects |= {next(iter(expected_objects)) + suffix for suffix in [".private", ".server"]}
            need({o["path"] for o in result["objects"]} == expected_objects, "native object companions")
            for o in result["objects"]:
                with z.open(o["path"]) as stream:
                    need(streamed(stream) == (o["bytes"], o["sha256"]), "actual native object bytes")
            all_reports.extend(original + generated)
            objects.extend(result["objects"])
        need(len(all_reports) == 130 and len(objects) == 29 and
             {o["path"] for o in objects} == {n for n in names if n.startswith("objects/")}, "all 130 reports and 29 actual native objects")
        need("failure.json" not in names, "no failure receipt in complete result")
        need(results["source_authentication_sha256"] == digest(z.read("source-authentication.json")) and
             results["runtime_pins_sha256"] == digest(z.read("runtime-pins.json")) and
             results["successful_setup_and_proof_commands"] == 49 and results["root_proved"] is False and
             results["registered_H2_proved"] is False and results["stock_verdict"] is None,
             "complete result hash/scope bindings")
        repaired = z.read("sources/AnnularUpperMass0366.lean")
        original = (expected_dir.parent / "original/AnnularUpperMass0366.lean").read_bytes()
        need(digest(original) == "8c61bce8a98402bdfadfd51a35db1e36352d518fa7c5de2721eee2da0cfbdb87" and
             digest(repaired) == "8a2ccd55c840ce1289ed63efda013a7c3420369241006992d2b220b6ac88d661" and
             repaired.replace(b"Finset.notMem_empty", b"not_mem_empty") == original and
             original.count(b"not_mem_empty") == 1, "exact reversible one-identifier repair")
        need(z.read("sources/ExpectedTypes.lean") == (expected_dir.parent / "original/ExpectedTypes.lean").read_bytes() and
             digest(z.read("sources/ExpectedTypes.lean")) == "da9eece5b13a584417b838b095becb6319f29d1c8b1972ebeb8f61f1e0e51f59",
             "four unchanged original expanded contracts")
        need(digest(z.read("sources/ForwardExpectedTypes.lean")) == CONTRACT_SHA and
             z.read("sources/ForwardExpectedTypes.lean") == (expected_dir / "ForwardExpectedTypes.lean").read_bytes(),
             "two unchanged literal forward-window contracts")
        driver = z.read("check.py").decode()
        previous_driver = (expected_dir.parent / "check.py").read_bytes()
        need(digest(previous_driver) == ACCEPTED_DRIVER_SHA, "accepted original driver pin")
        functions = lambda data: {node.name: ast.dump(node, include_attributes=False)
            for node in ast.parse(data).body if isinstance(node, ast.FunctionDef)}
        before, after = functions(previous_driver), functions(driver)
        need(set(before) == set(after) and
             {name for name in before if before[name] != after[name]} == {"source", "setup", "check"},
             "all thirteen unchanged helper function bodies")
        old_check = next(n for n in ast.parse(previous_driver).body
                         if isinstance(n, ast.FunctionDef) and n.name == "check")
        new_check = next(n for n in ast.parse(driver).body
                         if isinstance(n, ast.FunctionDef) and n.name == "check")
        target_loop = lambda node: next(n for n in ast.walk(node) if isinstance(n, ast.For) and
            isinstance(n.iter, ast.Subscript) and isinstance(n.iter.value, ast.Name) and
            n.iter.value.id == "binding")
        need(ast.dump(target_loop(old_check), include_attributes=False) ==
             ast.dump(target_loop(new_check), include_attributes=False),
             "unchanged entire strict compilation, axiom, native and object loop")
        extraction = j("source-extraction.json")
        need(extraction["exit_code"] == 0 and extraction["output_sha256"] == "09c45b123949af64bccfc762c69d0b3598a15ea455f779e13ea8b8003921c8c8", "original W96 extraction")
        for suffix in ["stdout", "stderr", "resources"]:
            need(digest(z.read("extraction/regenerate." + suffix)) == extraction[suffix + "_sha256"], "extraction stream")
        need(z.read("extraction/regenerate.stderr") == b"" and digest(z.read("extraction/W96WeightInput.lean")) == extraction["output_sha256"], "actual regenerated source")
        pins = j("runtime-pins.json")
        need(pins["formal_conjectures"] == manifest["formal_conjectures_commit"] and pins["mathlib"] == manifest["mathlib_commit"] and
             pins["packages"] == manifest["package_revisions"] and pins["executable_sha256"] == manifest["executable_sha256"] and
             pins["lake_manifest_sha256"] == digest(z.read("lake-manifest.json")) == manifest["formal_manifest_sha256"], "runtime pin records")
        need(all(pins["executables"][n]["sha256"] == h for n, h in manifest["executable_sha256"].items()), "recorded executable identities")
        need(j("runtime-archive.json") == {"bytes": manifest["lean_archive_bytes"], "sha256": manifest["lean_archive_sha256"]}, "recorded release archive identity")
        need(manifest["lean_commit"] in pins["lean_version"] and "4.33.1" in pins["lean_version"], "compiler version")
        log = (packet / "job.log").read_text()
        recorded = []
        for line in log.splitlines():
            line = re.sub(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d+Z ?", "", line)
            try:
                value = json.loads(line)
            except json.JSONDecodeError:
                continue
            if isinstance(value, dict) and "name" in value and "executed_argv" in value:
                recorded.append(value)
        need(recorded == commands, "all command records also match raw GitHub job log")
        result = {"schema": "e1191-late-forward-complete-research-authentication-v1", "session_id": "sess-20261211-2244-a0bd",
                  "reviewed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
                  "status": "AUTHENTICATED_COMPLETE_RESEARCH_GATE", "run_id": RUN, "job_id": JOB, "head_sha": HEAD,
                  "artifact_id": ARTIFACT, "artifact_bytes": ZIP_BYTES, "artifact_sha256": ZIP_SHA,
                  "zip_members": 227, "all_crc_and_226_payload_hashes_verified": True,
                  "source_bindings": source_rows, "commands": commands, "completed_modules": MODULES,
                  "completed_generated_axiom_reports": 112, "completed_original_axiom_reports": 18,
                  "all_actual_named_reports": all_reports, "actual_native_objects_and_companions": objects,
                  "original_extraction": extraction, "expanded_contracts": 6,
                  "runtime_pin_records": pins, "artifact_manifest": members,
                  "evidence_file_hashes": {p.name: {"bytes": p.stat().st_size, "sha256": digest(p.read_bytes())}
                                           for p in [packet / "run.json", packet / "jobs.json", packet / "artifacts.json", packet / "job.log"]},
                  "limits": ["This offline review authenticates the actual completed late forward-window compilation; it does not run Lean again.",
                             "All 15 exact modules, including all thirteen accepted sources, both new modules and six expanded contracts, passed the recorded gate.",
                             "Original target-module native replays are authenticated; no --fresh import-closure replay is claimed.",
                             "Runtime executable/release archive identities are authenticated records; those large payloads are absent from the artifact and were not rehashed offline.",
                             "Registered H2/root, stock acceptance, filing and upstream merge are not established."],
                  "registered_H2_proved": False, "root_proved": False, "stock_verdict": None}
        output.write_text(json.dumps(result, indent=2) + "\n")
        data = output.read_bytes()
        print(json.dumps({"status": result["status"], "path": str(output), "bytes": len(data), "sha256": digest(data)}))


if __name__ == "__main__":
    need(__debug__ and len(sys.argv) == 3, "usage: python3 authenticate_complete.py PACKET_DIRECTORY OUTPUT_JSON")
    main(sys.argv[1], sys.argv[2])
