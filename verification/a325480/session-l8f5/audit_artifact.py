"""Independently authenticate a downloaded final seed-25 research receipt.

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
    "partial_pins": "836c38b527121d3988ceaa4d0d3f1d1f0a0e8208b9f91bd623e7900a9a0d9b40",
    "partial_authenticator": "b14d441656ff1e74e3f0f3bdbfc3af34b00f44e051e6225b8512fe9ac1dda093",
    "seed_manifest": "3f3535a04d5eac1a5ba5bad7892cf12195b2eeeda50ce6c815500c4bf113849e",
    "lean": "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
    "formal": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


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
    parser.add_argument("--report", required=True, type=Path)
    args = parser.parse_args()
    report = {"session": "sess-20261211-2248-l8f5", "reviewer": "pr_audit",
              "utc": datetime.now(timezone.utc).isoformat(), "pins": PINS,
              "official_checked": False, "provenance_bound": False, "status": "INCOMPLETE", "checks": [], "failures": [],
              "limitations": ["This audits the saved evidence; it does not rerun Lean.",
                              "External Mathlib/core object digests are recorded but their binary payloads are not included in this artifact.",
                              "The overwritten pilot audit logs are historical only; only the final full-seed receipt is authenticated.",
                              "Full seed25 alone does not prove the ten-seed registered H2 target.",
                              "Workflow bytes were compared separately against the launch commit; the workflow is not part of this artifact audit."]}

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
        check(isinstance(launch["compiler_memory_mb"], int) and launch["compiler_memory_mb"] > 0, "Explicit compiler memory limit is pinned")
        pins = {**PINS, **launch, "run_id": str(launch["run_id"])}
        report["pins"] = pins
        report["launch_manifest_sha256"] = sha(args.launch.read_bytes())
        files = Files(args.artifact)
        if args.artifact.is_file():
            with args.artifact.open("rb") as stream:
                report["artifact_sha256"] = hashlib.file_digest(stream, "sha256").hexdigest()
            if args.artifact_sha256:
                api_digest = args.artifact_sha256.removeprefix("sha256:")
                check(re.fullmatch(r"[0-9a-f]{64}", api_digest) is not None, "Independent artifact digest has valid SHA-256 format")
                check(report["artifact_sha256"] == api_digest, "Artifact ZIP matches GitHub API digest")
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
            check(re.fullmatch(r"[0-9a-f]{64}", runtime[field]) is not None, "Runtime binary/manifest digest recorded: " + field)

        expected = {d["module"]: d["sha256"] for d in request["dependencies"]}
        canonical = {d["module"] for d in request["dependencies"] if d.get("canonical")}
        check(len(expected) == 13 and len(canonical) == 4, "All 13 pinned dependencies present")
        expected.update(seed["modules"])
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
        external_imports = set()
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
                expected_args = (["--root=.", "-j1", f"-M{pins['compiler_memory_mb']}", "-DElab.async=false"] + ([] if is_canonical else ["-DwarningAsError=true"]) + ["-o", stem + ".olean", stem + ".lean"]
                                 if label == "compiler" else ["-v", module])
                check(PurePosixPath(argv[0]).name == ("lean" if label == "compiler" else "leanchecker") and argv[1:] == expected_args,
                      "Exact verification command: " + module + "/" + label)
                log_name = module + "." + label + ".log"
                log = read("raw/" + log_name)
                check(stage["exit_code"] == 0 and stage["combined_output"] == log_name and stage["combined_output_sha256"] == sha(log),
                      "Successful command with authenticated raw log: " + module + "/" + label)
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
            check(PurePosixPath(stem).name + ".olean" in record["objects"], "Primary olean recorded: " + module)
            imports = re.findall(r"^(?:public\s+)?import\s+([A-Za-z][A-Za-z0-9_.]*)\s*$", source.decode(), re.M)
            check(set(imports) == set(record["direct_imports"]), "Complete direct-import inventory: " + module)
            for dep, imported in record["direct_imports"].items():
                if dep in expected:
                    dep_obj = "build/" + dep.replace(".", "/") + ".olean"
                    check(imported["olean_sha256"] == digest(dep_obj) and imported["sidecars"] == summary["records"][dep]["objects"],
                          "Local imported object identity: " + module + " -> " + dep)
                else:
                    external_imports.add(dep)

        audit_log = read("raw/AdaptiveResultAudit25.compiler.log").decode()
        printed = re.findall(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", audit_log)
        check([name for name, _ in printed] == [name for name, _ in claims], "All 47 exact declarations have axiom reports")
        axioms = {name: [s.strip() for s in value.split(",") if s.strip()] for name, value in printed}
        check(all(set(names) <= ALLOWED for names in axioms.values()), "Every requested declaration uses only approved axioms")
        expected_claims = [{"declaration": name, "expected_type": typ, "axioms": axioms[name]} for name, typ in claims]
        check(summary["claims"] == expected_claims, "Summary claims match exact source types and raw axiom output")
        partial_files = [n for n in files.names if n.endswith("verification/a325480/session-l8f5/partial-reuse.json")]
        check(len(partial_files) == 1 and files.digest(partial_files[0]) == pins["partial_pins"], "Exact reviewed failed-prefix origin pins uploaded")
        partial_pins = json.loads(files.read(partial_files[0]))
        auth_files = [n for n in files.names if n.endswith("verification/a325480/session-l8f5/prepare_partial_reuse.py")]
        check(len(auth_files) == 1 and files.digest(auth_files[0]) == pins["partial_authenticator"], "Exact reviewed failed-prefix authenticator uploaded")
        cert = json.loads(read("partial-reuse-certificate.json"))
        check(digest("partial-reuse-certificate.json") == summary["partial_reuse_certificate_sha256"], "Final summary binds unchanged partial-reuse certificate")
        check(cert["schema"] == "a325480-authenticated-failed-prefix-v1" and cert["prefix_authenticated"] is True
              and cert["source_run_complete"] is False and cert["source_run_conclusion"] == "failure"
              and cert["complete_seed"] is False and cert["official_checked"] is False,
              "Dependency reuse preserves the original failed/incomplete source status")
        check(cert["origin"] == partial_pins["origin"] and cert["partial_pins_sha256"] == pins["partial_pins"]
              and cert["authenticator_sha256"] == pins["partial_authenticator"]
              and cert["request_sha256"] == pins["request"] and cert["driver_checkout_commit"] == pins["commit"]
              and cert["fresh_runtime"] == runtime, "Reuse certificate binds reviewed provenance/current source/runtime")
        copied = partial_pins["expected_complete_modules"]
        check(len(copied) == 13 and cert["copied_modules"] == copied and set(cert["module_inventory"]) == set(copied)
              and cert["excluded_failed_module"] == "Owner36LookupBlocks" and "Owner36LookupBlocks" not in copied,
              "Only the thirteen explicitly complete modules are reused")
        check(set(copied) <= set(summary["reused_modules"]), "All thirteen authenticated dependencies were resumed")
        for module in copied:
            row = summary["records"][module]
            check(cert["module_inventory"][module] == {"source_sha256": row["source_sha256"], "objects": row["objects"],
                  "receipt_sha256": digest("raw/" + module + ".json")}, "Original reused receipt and objects preserved: " + module)
        provenance = "provenance/failed-seed25-prefix/"
        old_summary = json.loads(read(provenance + "failed-summary.json"))
        check(sha(read(provenance + "failed-summary.json")) == cert["source_summary_sha256"]
              and old_summary["complete"] is False and old_summary["github_sha"] == partial_pins["origin"]["head_sha"]
              and str(old_summary["github_run_id"]) == str(partial_pins["origin"]["run_id"]), "Original failure summary is preserved verbatim")
        failure_log = read(provenance + "Owner36LookupBlocks.compiler.log")
        check(sha(failure_log) == partial_pins["failed_compiler_log_sha256"] == cert["failed_compiler_log_sha256"]
              and b"Matroid.IsStrictMinor j" in failure_log, "Exact original notation failure remains in provenance")
        lookup_row = next(row for row in request["dependencies"] if row["module"] == "Owner36LookupBlocks")
        patched_lookup = read("build/Owner36LookupBlocks.lean")
        check(lookup_row["checkout"] == "owned" and patched_lookup.count(b"j < mid") == 1
              and sha(patched_lookup.replace(b"j < mid", b"j<mid")) == lookup_row["original_source"]["sha256"],
              "Owned Lookup differs from the original only by the two reviewed spaces")
        for label in ["replay.py", "request.json"]:
            wanted = pins["driver" if label == "replay.py" else "request"]
            found = [n for n in files.names if n.endswith("verification/a325480/session-l8f5/" + label)]
            check(len(found) == 1 and files.digest(found[0]) == wanted, "Uploaded frozen " + label)
        status = ("FINAL_FULL_SEED25_RECEIPT_AUTHENTICATED" if report["provenance_bound"]
                  else "INTERNALLY_CONSISTENT_EVIDENCE_EXTERNAL_PROVENANCE_UNBOUND")
        report.update(status=status, verified_module_count=61,
                      exact_declaration_count=47, approved_axioms=sorted(ALLOWED), external_imports=sorted(external_imports))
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
