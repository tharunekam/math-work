"""Authenticate the separately pinned full-seed25 run with the exact fourteen-module v2 prefix.

This checks evidence, not Lean proofs. A successful report still is not an OMA
acceptance receipt. Authentication requires the ZIP and its independent GitHub
API digest. An extracted root supports internal consistency review only.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import sys
import zipfile


PINS = {
    "request": "4f9ba930811c0401241b508cbcca1cb1f9c2c39f1e4ff5bad690410dfea0edaa",
    "partial_pins": "5b2a6d29c18c7d2d5d83675ed7a27c5b08d9023c695174a0c2fe5a6df6df13a7",
    "partial_authenticator": "d8c39d35eb89662e60d228c01eefcc8888a89522692064376120b8779276e772",
    "previous_authenticator": "b14d441656ff1e74e3f0f3bdbfc3af34b00f44e051e6225b8512fe9ac1dda093",
    "evidence": "214576ba3216daa49fc396cdff3af9e81b43a845c9598b6c3f50637e1f5cec80",
    "driver": "863dd8e9e1ff9925b98062846cc6ca80e222190e350de272a34f0b8d4b74586b",
    "workflow": "50f87477ae933b2e8107370c902df8348adeb98782ddd2fc00cde1ebcd034a62",
    "seed_manifest": "3f3535a04d5eac1a5ba5bad7892cf12195b2eeeda50ce6c815500c4bf113849e",
    "lean": "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
    "formal": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
RUNTIME_HASHES = {
    "compiler_sha256": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
    "leanchecker_sha256": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0",
    "lake_manifest_sha256": "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9",
}



def sha(data):
    return hashlib.sha256(data).hexdigest()


class Files:
    def __init__(self, path):
        self.path = path
        self.archive = zipfile.ZipFile(path) if path.is_file() else None
        entries = ([i.filename for i in self.archive.infolist() if not i.is_dir()]
                   if self.archive else [p.relative_to(path).as_posix() for p in path.rglob("*") if p.is_file()])
        if len(set(entries)) != len(entries):
            raise ValueError("Repeated artifact member")
        for name in entries:
            q = PurePosixPath(name)
            if q.is_absolute() or ".." in q.parts or "\\" in name:
                raise ValueError("Unsafe artifact path")
        self.names = set(entries)

    def read(self, name):
        if name not in self.names:
            raise ValueError("Missing artifact file: " + name)
        return self.archive.read(name) if self.archive else (self.path / name).read_bytes()

    def digest(self, name):
        if name not in self.names:
            raise ValueError("Missing artifact file: " + name)
        with (self.archive.open(name) if self.archive else (self.path / name).open("rb")) as stream:
            return hashlib.file_digest(stream, "sha256").hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--request", required=True, type=Path)
    parser.add_argument("--seed-manifest", required=True, type=Path)
    parser.add_argument("--launch", required=True, type=Path,
                        help="Reviewed immutable JSON pins: commit, run_id, driver, request, workflow, compiler_memory_mb")
    parser.add_argument("--artifact-sha256", help="GitHub artifact API digest, with or without sha256: prefix")
    parser.add_argument("--artifact-metadata", required=True, type=Path,
                        help="Independent post-completion GitHub artifacts response")
    parser.add_argument("--jobs-metadata", required=True, type=Path,
                        help="Independent post-completion GitHub jobs response")
    parser.add_argument("--workflow-source", required=True, type=Path,
                        help="Independently retrieved exact workflow bytes at the launch commit")
    parser.add_argument("--report", required=True, type=Path)
    args = parser.parse_args()
    report = {"session": "sess-20261211-2248-l8f5", "reviewer": "pr_audit",
              "utc": datetime.now(timezone.utc).isoformat(), "pins": PINS,
              "official_checked": False, "provenance_bound": False, "status": "INCOMPLETE", "checks": [], "failures": [],
              "limitations": ["This audits the saved evidence; it does not rerun Lean.",
                              "External Mathlib/core object digests are recorded but their binary payloads are not included in this artifact.",
                              "Only the exact fourteen-module v2 prefix may reuse its original12000 receipts; every fresh module must compile with24000.",
                              "Full seed25 alone does not prove the ten-seed registered H2 target.",
                              "Workflow bytes supplied separately must equal the independently reviewed frozen workflow hash."]}

    def check(condition, description):
        report["checks" if condition else "failures"].append(description)
        if not condition:
            raise ValueError(description)

    try:
        launch = json.loads(args.launch.read_bytes())
        required = {"commit", "run_id", "driver", "request", "workflow", "compiler_memory_mb"}
        check(set(launch) == required, "Launch manifest has the six exact immutable fields")
        check(re.fullmatch(r"[0-9a-f]{40}", launch["commit"]) is not None, "Launch head is a full commit SHA")
        check(str(launch["run_id"]).isdigit(), "Launch run ID is numeric")
        for field in ["driver", "request", "workflow"]:
            check(re.fullmatch(r"[0-9a-f]{64}", launch[field]) is not None, "Launch SHA-256 pin: " + field)
        check(launch["request"] == PINS["request"], "Launch preserves independently reviewed input request")
        check(launch["compiler_memory_mb"] == 24000, "Fresh fullseed module memory allowance is exactly 24000")
        check(launch["driver"] == PINS["driver"] and launch["workflow"] == PINS["workflow"], "Frozen fullseed driver/workflow match reviewed source bytes")
        pins = {**PINS, **launch, "run_id": str(launch["run_id"])}
        report["pins"] = pins
        report["launch_manifest_sha256"] = sha(args.launch.read_bytes())
        check(sha(args.workflow_source.read_bytes()) == pins["workflow"], "Exact independently frozen workflow bytes")
        artifacts = json.loads(args.artifact_metadata.read_bytes())["artifacts"]
        check(len(artifacts) == 1, "Exactly one GitHub artifact belongs to the reviewed fullseed job")
        artifact = artifacts[0]
        check(artifact["workflow_run"]["id"] == int(pins["run_id"])
              and artifact["workflow_run"]["head_sha"] == pins["commit"] and artifact["expired"] is False,
              "Independent artifact API binds exact hosted run and source commit")
        check(artifact["name"] == f"a325480-seed25-resource24-l8f5-{pins['run_id']}-1",
              "Independent artifact name has the exact fullseed scope and attempt")
        jobs = json.loads(args.jobs_metadata.read_bytes())["jobs"]
        check(len(jobs) == 1 and jobs[0]["run_id"] == int(pins["run_id"])
              and jobs[0]["name"] == "seed25-resource24"
              and jobs[0]["status"] == "completed" and jobs[0]["conclusion"] == "success",
              "Independent GitHub job metadata confirms exact fullseed success")
        report.update(artifact_id=artifact["id"], job_id=jobs[0]["id"])
        files = Files(args.artifact)
        if args.artifact.is_file():
            with args.artifact.open("rb") as stream:
                report["artifact_sha256"] = hashlib.file_digest(stream, "sha256").hexdigest()
            api_digest = artifact["digest"].removeprefix("sha256:")
            check(re.fullmatch(r"[0-9a-f]{64}", api_digest) is not None, "Independent artifact digest has valid SHA-256 format")
            check(report["artifact_sha256"] == api_digest and args.artifact.stat().st_size == artifact["size_in_bytes"],
                  "Artifact ZIP bytes and size match independent GitHub API digest")
            if args.artifact_sha256:
                check(args.artifact_sha256.removeprefix("sha256:") == api_digest, "Additional independent artifact digest agrees")
            report["provenance_bound"] = True
        else:
            check(args.artifact_sha256 is None, "ZIP digest cannot authenticate an extracted directory")
        request_bytes, seed_bytes = args.request.read_bytes(), args.seed_manifest.read_bytes()
        check(sha(request_bytes) == pins["request"], "Independent reviewed request is pinned")
        check(sha(seed_bytes) == pins["seed_manifest"], "Independent original seed manifest is pinned")
        request, seed = json.loads(request_bytes), json.loads(seed_bytes)
        candidates = []
        for name in sorted(files.names):
            if PurePosixPath(name).name == "summary.json":
                item = json.loads(files.read(name))
                if (item.get("session") == request["session"] and "records" in item
                        and item.get("driver_checkout_commit") == pins["commit"]
                        and str(item.get("github_run_id")) == pins["run_id"]):
                    candidates.append((name, item))
        check(len(candidates) == 1, "Exactly one final replay summary exists")
        summary_name, summary = candidates[0]
        prefix = str(PurePosixPath(summary_name).parent)
        prefix = "" if prefix == "." else prefix + "/"

        def read(name):
            return files.read(prefix + name)

        def digest(name):
            return files.digest(prefix + name)

        report["summary"] = {k: summary.get(k) for k in ["complete", "failure", "seed", "groups", "offsets", "tree_nodes", "assembly_checked", "github_sha", "github_run_id", "github_run_attempt"]}
        sums = {}
        for line in read("SHA256SUMS").decode().splitlines():
            value, name = line.split("  ", 1)
            check(name not in sums and re.fullmatch(r"[0-9a-f]{64}", value), "Valid unique checksum entry: " + name)
            sums[name] = value
        present = {p[len(prefix):] for p in files.names if p.startswith(prefix)} - {"SHA256SUMS"}
        check(present == set(sums), "Checksum inventory covers every final result file")
        for name, wanted in sums.items():
            check(digest(name) == wanted, "Checksum matches: " + name)
        check(summary["driver_checkout_commit"] == pins["commit"] == summary["github_sha"], "Driver checkout and hosted head equal launch commit")
        check(str(summary["github_run_id"]) == pins["run_id"], "Receipt belongs to expected run")
        check(str(summary["github_run_attempt"]) == "1", "Receipt belongs to the exactly pinned first attempt")
        check(summary["driver_sha256"] == pins["driver"] and summary["request_sha256"] == pins["request"], "Receipt binds frozen driver and request")
        check(summary["source_revisions"] == request["revisions"], "Exact canonical/worker/seeds/runtime revisions recorded")
        check(summary["official_checked"] is False, "Research receipt is not labeled official acceptance")
        check(summary["complete"] is True and summary["failure"] is None, "Final replay completed successfully")
        check(summary["seed"] == 25 and summary["all_groups"] is True and summary["assembly_checked"] is True, "Original full seed25 assembly was checked")
        check(summary["groups"] == list(range(23)) and summary["offsets"] == 71 and summary["tree_nodes"] == 7784, "All 23 groups cover 71 offsets and 7784 tree nodes")
        runtime = json.loads(read("runtime.json"))
        check(runtime == summary["runtime"], "Runtime receipt matches final summary")
        check("version 4.33.1," in runtime["version"] and pins["lean"] in runtime["version"], "Exact Lean compiler version and commit")
        check(runtime["formal_commit"] == pins["formal"] and runtime["mathlib_commit"] == pins["mathlib"], "Exact Formal Conjectures and Mathlib revisions")
        for field in ["compiler_sha256", "leanchecker_sha256", "lake_manifest_sha256"]:
            check(runtime[field] == RUNTIME_HASHES[field], "Exact runtime binary/manifest digest: " + field)

        expected = {d["module"]: d["sha256"] for d in request["dependencies"]}
        canonical = {d["module"] for d in request["dependencies"] if d.get("canonical")}
        check(len(expected) == 13 and len(canonical) == 4, "All 13 pinned dependencies present")
        expected.update(seed["modules"])
        copied_expected = {d["module"] for d in request["dependencies"]} | {"Owner36Adaptive25G00Data"}
        check(len(copied_expected) == 14, "Exactly fourteen v2 prefix modules are eligible for the original 12000 allowance")
        check(summary["resource_policy"] == {
            "schema": "a325480-seed25-resource24-v1",
            "fresh_compiler_memory_megabytes": 24000,
            "authenticated_prefix_compiler_memory_megabytes": 12000,
            "prefix_schema": "a325480-authenticated-failed-prefix-v2",
            "fresh_modules_reused": False,
            "fresh_command_timeout_seconds": 1800,
            "fresh_command_kill_grace_seconds": 30,
            "authenticated_prefix_modules": sorted(copied_expected),
        }, "Exact typed resource policy permits no fresh-module reuse or old-cap substitution")
        claims, audit_lines = [], []
        for group in seed["groups"]:
            audit_lines.append("import " + group["result"])
            ns = group["data"].removesuffix("Data") + ".Owner36FullChecks"
            claims += [(ns + ".allAuthentic", "Owner36Mask.Authentic " + ns + ".packedOracle"),
                       (f"A325480Modular.AnchorCertificate.adaptive_25_span_{group['lo']}_{group['hi']}",
                        f"A325480Modular.AnchorCertificate.Covered 25 {group['lo']} {group['hi']}")]
        audit_lines += ["import Owner36AdaptiveSeed25", "", "/-! Exact registered types and recursive axiom reports for the selected original adaptive results. -/", "",
                        "open private A325480Modular.checkOwnerSeed from OMAReductions.R_oeis_a325480_R1_H3_R2", ""]
        claims.append(("A325480Modular.AnchorCertificate.checkedAdaptiveSeed25", "A325480Modular.checkOwnerSeed 36 25 = true"))
        for name, typ in claims:
            audit_lines += [f"example : {typ} := {name}", "#check " + name, "#print axioms " + name]
        audit_source = ("\n".join(audit_lines) + "\n").encode()
        expected["AdaptiveResultAudit25"] = sha(audit_source)
        check(set(summary["records"]) == set(expected) and len(expected) == 61, "Exactly 61 final dependency/source/audit module receipts")
        check(set(summary["staged_sources"]) == set(expected), "Staged source inventory includes final type audit")
        check(json.loads(read("sources.json")) == summary["staged_sources"], "Final sources manifest equals the exact sixty-one-module summary inventory")
        expected_source_paths = {prefix + "build/" + module.replace(".", "/") + ".lean" for module in expected}
        actual_source_paths = {name for name in files.names if name.startswith(prefix + "build/") and name.endswith(".lean")}
        check(actual_source_paths == expected_source_paths, "Build contains exactly the sixty-one expected Lean sources")
        external_imports, measured_resources = set(), []
        expected_object_paths = set()
        for module, wanted in expected.items():
            stem = module.replace(".", "/")
            source = read("build/" + stem + ".lean")
            check(sha(source) == wanted == summary["staged_sources"][module]["source_sha256"], "Pinned source bytes: " + module)
            record = summary["records"][module]
            check(record == json.loads(read("raw/" + module + ".json")), "Module receipt equals summary: " + module)
            check(record["complete"] is True and record["module"] == module and record["source_sha256"] == wanted and record["runtime"] == runtime,
                  "Completed module has exact source/runtime: " + module)
            is_canonical = module in canonical
            check(record["canonical_ancestor"] == is_canonical, "Canonical status: " + module)
            stages = record["stages"]
            check([s["stage"] for s in stages] == (["compiler"] if is_canonical else ["compiler", "kernel"]), "Required compiler/kernel stages: " + module)
            for stage in stages:
                label, argv = stage["stage"], stage["argv"]
                expected_args = (["--root=.", "-j1", f"-M{12000 if module in copied_expected else 24000}", "-DElab.async=false"] + ([] if is_canonical else ["-DwarningAsError=true"]) + ["-o", stem + ".olean", stem + ".lean"]
                                 if label == "compiler" else ["-v", module])
                check(PurePosixPath(argv[0]).name == ("lean" if label == "compiler" else "leanchecker") and argv[1:] == expected_args,
                      "Exact verification command: " + module + "/" + label)
                log_name = module + "." + label + ".log"
                log = read("raw/" + log_name)
                check(stage["exit_code"] == 0 and stage["combined_output"] == log_name and stage["combined_output_sha256"] == sha(log),
                      "Successful command with authenticated raw log: " + module + "/" + label)
                if module not in copied_expected:
                    resources_name = module + "." + label + ".resources"
                    resources = read("raw/" + resources_name)
                    executed = stage["executed_argv"]
                    check(stage["resources"] == resources_name and stage["resources_sha256"] == sha(resources)
                          and executed[:3] == ["/usr/bin/time", "-v", "-o"]
                          and PurePosixPath(executed[3]).name == resources_name
                          and executed[4:7] == ["timeout", "--kill-after=30s", "1800s"] and executed[7:] == argv,
                          "Actual fresh timed command and raw resource stream: " + module + "/" + label)
                    check(PurePosixPath(stage["cwd"]).name == "build"
                          and PurePosixPath(executed[3]).parent == PurePosixPath(stage["cwd"]).parent / "raw",
                          "Actual fresh command directory and resource destination: " + module + "/" + label)
                    resource_text = resources.decode()
                    rss = re.findall(r"Maximum resident set size \(kbytes\):\s*(\d+)", resource_text)
                    check(len(rss) == 1 and re.search(r"Exit status:\s*0\s*$", resource_text) is not None,
                          "Actual successful GNU time resource report: " + module + "/" + label)
                    measured_resources.append({"module": module, "stage": label, "seconds": stage["seconds"],
                                               "maximum_rss_kib": int(rss[0]), "resources_sha256": sha(resources)})
                if not is_canonical:
                    check(b"sorryAx" not in log, "No sorryAx in new-module log: " + module + "/" + label)
                if label == "kernel":
                    check(log.decode().strip() == "replaying " + module, "Clean independent kernel output: " + module)
            folder = str(PurePosixPath("build/" + stem).parent) + "/"
            object_prefix = prefix + folder + PurePosixPath(stem).name + ".olean"
            actual_objects = {n[len(prefix + folder):] for n in files.names
                              if n.startswith(object_prefix) and "/" not in n[len(prefix + folder):]}
            check(actual_objects == set(record["objects"]), "Complete native object/sidecar inventory: " + module)
            for name, wanted_object in record["objects"].items():
                check("/" not in name and digest(folder + name) == wanted_object, "Native object/sidecar checksum: " + module + "/" + name)
                expected_object_paths.add(prefix + folder + name)
            check(PurePosixPath(stem).name + ".olean" in record["objects"], "Primary olean recorded: " + module)
            check(read("build/" + stem + ".olean").startswith(b"olean"), "Primary object has native Lean format: " + module)
            imports = re.findall(r"^(?:public\s+)?import\s+([A-Za-z][A-Za-z0-9_.]*)\s*$", source.decode(), re.M)
            check(set(imports) == set(record["direct_imports"]), "Complete direct-import inventory: " + module)
            for dep, imported in record["direct_imports"].items():
                if dep in expected:
                    dep_obj = "build/" + dep.replace(".", "/") + ".olean"
                    check(imported["olean_sha256"] == digest(dep_obj) and imported["sidecars"] == summary["records"][dep]["objects"],
                          "Local imported object identity: " + module + " -> " + dep)
                else:
                    external_imports.add(dep)
                    check(re.fullmatch(r"[0-9a-f]{64}", imported["olean_sha256"]) is not None
                          and imported["sidecars"].get(dep.split(".")[-1] + ".olean") == imported["olean_sha256"]
                          and all(re.fullmatch(r"[0-9a-f]{64}", value) is not None for value in imported["sidecars"].values()),
                          "Genuine hosted external import has recorded complete native digests: " + module + " -> " + dep)

        actual_object_paths = {name for name in files.names if name.startswith(prefix + "build/")
                               and ".olean" in PurePosixPath(name).name}
        check(actual_object_paths == expected_object_paths, "Build contains no unrecorded native proof objects or sidecars")

        audit_log = read("raw/AdaptiveResultAudit25.compiler.log").decode()
        printed = re.findall(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", audit_log)
        check([name for name, _ in printed] == [name for name, _ in claims], "All 47 exact declarations have axiom reports")
        axioms = {name: [s.strip() for s in value.split(",") if s.strip()] for name, value in printed}
        check(all(set(names) <= ALLOWED for names in axioms.values()), "Every requested declaration uses only approved axioms")
        expected_claims = [{"declaration": name, "expected_type": typ, "axioms": axioms[name]} for name, typ in claims]
        check(summary["claims"] == expected_claims, "Summary claims match exact source types and raw axiom output")
        def session_file(relative, wanted):
            found = [n for n in files.names if n.endswith("verification/a325480/session-l8f5/" + relative)]
            check(len(found) == 1 and files.digest(found[0]) == wanted,
                  "Exact reviewed uploaded session file: " + relative)
            return files.read(found[0])

        partial_pins = json.loads(session_file("partial3-reuse.json", pins["partial_pins"]))
        session_file("prepare_partial3_reuse.py", pins["partial_authenticator"])
        session_file("prepare_partial_reuse.py", pins["previous_authenticator"])
        session_file("followon/evidence.py", pins["evidence"])
        cert = json.loads(read("partial3-reuse-certificate.json"))
        check(digest("partial3-reuse-certificate.json") == summary["partial3_reuse_certificate_sha256"],
              "Final summary binds the unchanged typed v2 partial certificate")
        check(cert["schema"] == "a325480-authenticated-failed-prefix-v2" and cert["prefix_authenticated"] is True
              and cert["source_run_complete"] is False and cert["source_run_conclusion"] == "failure"
              and cert["complete_seed"] is False and cert["official_checked"] is False,
              "V2 prefix preserves the original failed and incomplete seed scope")
        check(cert["origin"] == partial_pins["origin"] and cert["partial_pins_sha256"] == pins["partial_pins"]
              and cert["authenticator_sha256"] == pins["partial_authenticator"]
              and cert["request_sha256"] == pins["request"] and cert["driver_checkout_commit"] == pins["commit"]
              and cert["fresh_runtime"] == runtime and cert["original_commands_and_logs_preserved"] is True,
              "V2 certificate binds exact reviewed origin, current checkout, sources, runtime, and native commands")
        check(cert["shared_code_sha256"] == {"prepare_partial_reuse.py": pins["previous_authenticator"],
                                            "followon/evidence.py": pins["evidence"]},
              "V2 certificate binds both unchanged reviewed shared authenticators")
        copied = partial_pins["expected_complete_modules"]
        check(len(copied) == 14 and set(copied) == copied_expected and cert["copied_modules"] == copied
              and set(cert["module_inventory"]) == copied_expected
              and cert["excluded_failed_module"] == partial_pins["failed_module"] == "Owner36Adaptive25G00Result"
              and "Owner36Adaptive25G00Result" not in copied_expected,
              "Exactly the fourteen completed v2 modules retain original12000 receipts; failed Result excluded")
        check(set(copied) == set(summary["reused_modules"]) and len(summary["reused_modules"]) == 14,
              "Only the fourteen certified prefix modules were reused; every other module is freshly compiled")
        for module in copied:
            row = summary["records"][module]
            check(cert["module_inventory"][module] == {"source_sha256": row["source_sha256"], "objects": row["objects"],
                  "receipt_sha256": digest("raw/" + module + ".json")},
                  "V2 original source, native receipt bytes, and objects preserved: " + module)

        def verify_failed_download(folder, spec, job_id):
            download = json.loads(read(folder + "download.json"))
            check(download["pins"] == spec and download["archive_sha256"] == spec["artifact_sha256"]
                  and download["workflow_sha256"] == spec["workflow_sha256"], "Retained failed download pins: " + folder)
            run, job, artifact = download["run"], download["job"], download["artifact"]
            check(run["id"] == spec["run_id"] and run["head_sha"] == spec["head_sha"] and run["run_attempt"] == spec["run_attempt"]
                  and run["path"] == spec["workflow_path"] and run["status"] == "completed" and run["conclusion"] == "failure",
                  "Retained actual failed run identity: " + folder)
            check(job["id"] == job_id and job["run_id"] == spec["run_id"] and job["head_sha"] == spec["head_sha"]
                  and job["name"] == spec["job_name"] and job["status"] == "completed" and job["conclusion"] == "failure",
                  "Retained actual failed job identity: " + folder)
            check(artifact["id"] == spec["artifact_id"] and artifact["name"] == spec["artifact_name"]
                  and artifact["digest"] == "sha256:" + spec["artifact_sha256"] and artifact["size_in_bytes"] == spec["artifact_size"]
                  and artifact["workflow_run"]["id"] == spec["run_id"] and artifact["workflow_run"]["head_sha"] == spec["head_sha"],
                  "Retained exact failed artifact identity/digest: " + folder)
            check(digest(folder + "source-workflow.yml") == spec["workflow_sha256"], "Retained original workflow bytes: " + folder)
            check(digest(folder + "original-request.json") == spec["request_sha256"]
                  and digest(folder + "original-replay.py") == spec["driver_sha256"], "Retained original driver and request: " + folder)
            return download

        provenance = "provenance/failed-seed25-prefix-v2/"
        spec = partial_pins["origin"]
        verify_failed_download(provenance, spec, spec["job_id"])
        old_summary = json.loads(read(provenance + "failed-summary.json"))
        check(digest(provenance + "failed-summary.json") == cert["source_summary_sha256"]
              and old_summary["complete"] is False and old_summary["all_groups"] is False and old_summary["official_checked"] is False
              and old_summary["github_sha"] == old_summary["driver_checkout_commit"] == spec["head_sha"]
              and str(old_summary["github_run_id"]) == str(spec["run_id"]) and int(old_summary["github_run_attempt"]) == spec["run_attempt"]
              and old_summary["driver_sha256"] == spec["driver_sha256"] and old_summary["request_sha256"] == spec["request_sha256"]
              and old_summary["runtime"] == runtime and old_summary["source_revisions"] == request["revisions"],
              "Exact original third-run failure/source/runtime summary is preserved")
        check(set(old_summary["records"]) == copied_expected and old_summary["groups"] == [0]
              and set(old_summary["staged_sources"]) == set(expected) - {"AdaptiveResultAudit25"},
              "Third-run completed prefix and original sixty-source coverage remain exact")
        for module, source_hash in expected.items():
            if module != "AdaptiveResultAudit25":
                check(old_summary["staged_sources"][module]["source_sha256"] == source_hash,
                      "Original third-run source pin retained: " + module)
        for module in copied:
            check(old_summary["records"][module] == summary["records"][module], "Third-run native success receipt unchanged: " + module)
        failed = "Owner36Adaptive25G00Result"
        failure_log = read(provenance + failed + ".compiler.log")
        failure = json.loads(read(provenance + failed + ".json"))
        check(sha(failure_log) == partial_pins["failed_compiler_log_sha256"] == cert["failed_compiler_log_sha256"]
              and b"checkBlock 25 2 3" in failure_log and b"did not reduce to `isTrue` or `isFalse`" in failure_log
              and b"sorryAx" in failure_log and old_summary["failure"] == failed + " compiler failed: " + failure_log.decode()[-2000:],
              "Exact original failed offset2 Result diagnostic remains historical provenance")
        check(failure["module"] == failed and failure["complete"] is False and failure["source_sha256"] == expected[failed]
              and failure["runtime"] == runtime and failure["canonical_ancestor"] is False and len(failure["stages"]) == 1,
              "Original Result failure was not promoted into the copied successful prefix")
        failed_stage = failure["stages"][0]
        check(failed_stage["stage"] == "compiler" and failed_stage["exit_code"] == 1
              and PurePosixPath(failed_stage["argv"][0]).name == "lean"
              and failed_stage["argv"][1:] == ["--root=.", "-j1", "-M12000", "-DElab.async=false", "-DwarningAsError=true", "-o", failed + ".olean", failed + ".lean"]
              and failed_stage["combined_output_sha256"] == sha(failure_log), "Historical Result failure has its genuine old command and log")

        lineage = partial_pins["lineage"]
        check(cert["preserved_prior_lineage"] == lineage, "Exact prior thirteen-module lineage retained in v2 certificate")
        prior_cert_name = provenance + "prior-prefix-certificate.json"
        prior_cert = json.loads(read(prior_cert_name))
        check(digest(prior_cert_name) == lineage["certificate_sha256"] == old_summary["partial_reuse_certificate_sha256"],
              "Original v1 certificate bytes retained")
        old_copied = copied_expected - {"Owner36LookupBlocks"}
        check(len(old_copied) == 13 and prior_cert["copied_modules"] == lineage["expected_complete_modules"]
              and set(prior_cert["copied_modules"]) == old_copied and set(prior_cert["module_inventory"]) == old_copied
              and set(old_summary["reused_modules"]) == old_copied,
              "Exact original thirteen-module source cache inventory retained")
        check(prior_cert["schema"] == "a325480-authenticated-failed-prefix-v1" and prior_cert["prefix_authenticated"] is True
              and prior_cert["source_run_complete"] is False and prior_cert["source_run_conclusion"] == "failure"
              and prior_cert["complete_seed"] is False and prior_cert["official_checked"] is False
              and prior_cert["excluded_failed_module"] == "Owner36LookupBlocks"
              and prior_cert["origin"] == lineage["origin"] and prior_cert["partial_pins_sha256"] == lineage["partial_pins_sha256"]
              and prior_cert["authenticator_sha256"] == pins["previous_authenticator"]
              and prior_cert["driver_checkout_commit"] == spec["head_sha"] and prior_cert["request_sha256"] == pins["request"]
              and prior_cert["fresh_runtime"] == runtime and prior_cert["original_commands_and_logs_preserved"] is True,
              "Original v1 certificate keeps its actual failure scope, source, and runtime")
        for module in old_copied:
            check(prior_cert["module_inventory"][module] == cert["module_inventory"][module], "Original thirteen-module native bytes unchanged: " + module)
        prior_folder = provenance + "prior-prefix-lineage/"
        verify_failed_download(prior_folder, lineage["origin"], lineage["source_job_id"])
        check(digest(prior_folder + "download.json") == lineage["download_sha256"], "Original v1 authenticated download metadata bytes retained")
        prior_summary = json.loads(read(prior_folder + "failed-summary.json"))
        check(digest(prior_folder + "failed-summary.json") == prior_cert["source_summary_sha256"]
              and prior_summary["complete"] is False and prior_summary["official_checked"] is False
              and prior_summary["github_sha"] == lineage["origin"]["head_sha"]
              and str(prior_summary["github_run_id"]) == str(lineage["origin"]["run_id"])
              and set(prior_summary["records"]) == old_copied, "Exact original second-run incomplete summary retained")
        for module in old_copied:
            check(prior_summary["records"][module] == summary["records"][module], "Original second-run native success receipt unchanged: " + module)
        lookup_failure_log = read(prior_folder + "Owner36LookupBlocks.compiler.log")
        check(sha(lookup_failure_log) == lineage["failed_compiler_log_sha256"] == prior_cert["failed_compiler_log_sha256"]
              and b"Matroid.IsStrictMinor j" in lookup_failure_log,
              "Original failed Lookup notation diagnostic remains provenance")
        lookup_row = next(row for row in request["dependencies"] if row["module"] == "Owner36LookupBlocks")
        patched_lookup = read("build/Owner36LookupBlocks.lean")
        check(lookup_row["checkout"] == "owned" and patched_lookup.count(b"j < mid") == 1
              and sha(patched_lookup.replace(b"j < mid", b"j<mid")) == lookup_row["original_source"]["sha256"],
              "Owned Lookup differs from the original only by the two reviewed spaces")
        lookup_failure = json.loads(read(prior_folder + "Owner36LookupBlocks.json"))
        check(lookup_failure["module"] == "Owner36LookupBlocks" and lookup_failure["complete"] is False
              and lookup_failure["source_sha256"] == lookup_row["original_source"]["sha256"]
              and lookup_failure["runtime"] == runtime and len(lookup_failure["stages"]) == 1
              and lookup_failure["stages"][0]["exit_code"] == 1 and lookup_failure["stages"][0]["combined_output_sha256"] == sha(lookup_failure_log),
              "Original notation failure remains an unaccepted module receipt")
        session_file("resource24/replay.py", pins["driver"])
        session_file("request.json", pins["request"])
        check(len(measured_resources) == 94, "All forty-seven fresh modules have separate compiler and kernel resource receipts")
        status = ("FINAL_FULL_SEED25_RECEIPT_AUTHENTICATED" if report["provenance_bound"]
                  else "INTERNALLY_CONSISTENT_EVIDENCE_EXTERNAL_PROVENANCE_UNBOUND")
        report.update(status=status, verified_module_count=61,
                      exact_declaration_count=47, approved_axioms=sorted(ALLOWED), external_imports=sorted(external_imports),
                      authenticated_prefix_module_count=14, fresh_module_count=47, measured_resources=measured_resources,
                      registered_H2_proved=False)
    except Exception as exc:
        report["status"] = "NOT_AUTHENTICATED"
        report["error"] = str(exc)
    report["check_count"] = len(report["checks"])
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k not in ("checks", "pins")}, indent=2))
    return (0 if report["status"] == "FINAL_FULL_SEED25_RECEIPT_AUTHENTICATED" else
            2 if report["status"] == "INTERNALLY_CONSISTENT_EVIDENCE_EXTERNAL_PROVENANCE_UNBOUND" else 1)


if __name__ == "__main__":
    raise SystemExit(main())
