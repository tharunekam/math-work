"""Independently authenticate a downloaded final seed-25 research receipt.

This checks evidence, not Lean proofs. A successful report still is not an OMA
acceptance receipt. Run against the Actions artifact ZIP, or its extracted root.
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
    "commit": "2d37958ec6d7a14ac504325b7316c20fb732cef2",
    "run_id": "48894698213",
    "driver": "ef1bed8091a7da49986517eae7677770e5d7b2ae13f4a23bf8246f301a47458f",
    "request": "74ca8927473695984ea1e54637a3097dc71b437431f92cd4ae56d84fc292ef9a",
    "workflow": "53bb2c5cdf67501d06f0bd87e1b00b60a561aa1dd705b371399f787f9f16b0c9",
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
    parser.add_argument("--artifact-sha256", help="GitHub artifact API digest, with or without sha256: prefix")
    parser.add_argument("--report", required=True, type=Path)
    args = parser.parse_args()
    report = {"session": "sess-20261211-2248-l8f5", "reviewer": "pr_audit",
              "utc": datetime.now(timezone.utc).isoformat(), "pins": PINS,
              "official_checked": False, "status": "INCOMPLETE", "checks": [], "failures": [],
              "limitations": ["This audits the saved evidence; it does not rerun Lean.",
                              "External Mathlib/core object digests are recorded but their binary payloads are not included in this artifact.",
                              "The overwritten pilot audit logs are historical only; only the final full-seed receipt is authenticated.",
                              "Full seed25 alone does not prove the ten-seed registered H2 target."]}

    def check(condition, description):
        report["checks" if condition else "failures"].append(description)
        if not condition:
            raise ValueError(description)

    try:
        files = Files(args.artifact)
        if args.artifact.is_file():
            with args.artifact.open("rb") as stream:
                report["artifact_sha256"] = hashlib.file_digest(stream, "sha256").hexdigest()
            if args.artifact_sha256:
                check(report["artifact_sha256"] == args.artifact_sha256.removeprefix("sha256:"), "Artifact ZIP matches GitHub API digest")
        request_bytes, seed_bytes = args.request.read_bytes(), args.seed_manifest.read_bytes()
        check(sha(request_bytes) == PINS["request"], "Independent reviewed request is pinned")
        check(sha(seed_bytes) == PINS["seed_manifest"], "Independent original seed manifest is pinned")
        request, seed = json.loads(request_bytes), json.loads(seed_bytes)
        candidates = []
        for name in sorted(files.names):
            if PurePosixPath(name).name == "summary.json":
                item = json.loads(files.read(name))
                if item.get("session") == request["session"] and "records" in item:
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
        check(summary["driver_checkout_commit"] == PINS["commit"] == summary["github_sha"], "Driver checkout and hosted head equal launch commit")
        check(str(summary["github_run_id"]) == PINS["run_id"], "Receipt belongs to expected run")
        check(summary["driver_sha256"] == PINS["driver"] and summary["request_sha256"] == PINS["request"], "Receipt binds frozen driver and request")
        check(summary["source_revisions"] == request["revisions"], "Exact canonical/worker/seeds/runtime revisions recorded")
        check(summary["official_checked"] is False, "Research receipt is not labeled official acceptance")
        check(summary["complete"] is True and summary["failure"] is None, "Final replay completed successfully")
        check(summary["seed"] == 25 and summary["all_groups"] is True and summary["assembly_checked"] is True, "Original full seed25 assembly was checked")
        check(summary["groups"] == list(range(23)) and summary["offsets"] == 71 and summary["tree_nodes"] == 7784, "All 23 groups cover 71 offsets and 7784 tree nodes")
        runtime = json.loads(read("runtime.json"))
        check(runtime == summary["runtime"], "Runtime receipt matches final summary")
        check("version 4.33.1," in runtime["version"] and PINS["lean"] in runtime["version"], "Exact Lean compiler version and commit")
        check(runtime["formal_commit"] == PINS["formal"] and runtime["mathlib_commit"] == PINS["mathlib"], "Exact Formal Conjectures and Mathlib revisions")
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
                expected_args = (["--root=.", "-j1", "-M5200", "-DElab.async=false"] + ([] if is_canonical else ["-DwarningAsError=true"]) + ["-o", stem + ".olean", stem + ".lean"]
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
        for label in ["replay.py", "request.json"]:
            wanted = PINS["driver" if label == "replay.py" else "request"]
            found = [n for n in files.names if n.endswith("verification/a325480/session-l8f5/" + label)]
            check(len(found) == 1 and files.digest(found[0]) == wanted, "Uploaded frozen " + label)
        report.update(status="FINAL_FULL_SEED25_RECEIPT_AUTHENTICATED", verified_module_count=61,
                      exact_declaration_count=47, approved_axioms=sorted(ALLOWED), external_imports=sorted(external_imports))
    except Exception as exc:
        report["status"] = "NOT_AUTHENTICATED"
        report["error"] = str(exc)
    report["check_count"] = len(report["checks"])
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k not in ("checks", "pins")}, indent=2))
    return 0 if report["status"] == "FINAL_FULL_SEED25_RECEIPT_AUTHENTICATED" else 1


if __name__ == "__main__":
    raise SystemExit(main())
