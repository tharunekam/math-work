#!/usr/bin/env python3
"""Inert E107 registered-H2 assembly gate; never substitutes for upstream acceptance.

Reuse only already authenticated quadrant artifacts. Check the complete native
dependency graph, then strictly compile and independently replay exactly two new
modules. Reused imports are not described as freshly kernel-replayed. The shipped
request is disabled and deliberately lacks the four future artifact bindings.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import time
import zipfile

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROOT = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2"
ROOT_MODULE = "OMAReductions." + ROOT.removeprefix("OMA.")
TARGET = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2"
FLAGS = ["--root=.", "-j1", "-M24000", "-DElab.async=false",
         "-DwarningAsError=true", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false", "--json"]
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*\Z")


def need(value, message):
    if not value:
        raise ValueError(message)


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def pin(data, expected, label):
    actual = identity(data)
    need(all(actual[k] == expected[k] for k in actual), "Byte identity differs: " + label)
    return actual


def relative(text):
    need(isinstance(text, str) and bool(text), "Missing relative path")
    path = PurePosixPath(text)
    need(not path.is_absolute() and ".." not in path.parts and "\0" not in text,
         "Unsafe relative path")
    return Path(*path.parts)


def local(root, text):
    path = root / relative(text)
    need(path.is_file() and not path.is_symlink()
         and path.resolve().is_relative_to(root.resolve()), "Missing regular input: " + text)
    return path


def pointer(value, keys):
    need(isinstance(keys, list) and keys, "Missing exact JSON record pointer")
    for key in keys:
        value = value[key]
    return value


def module_path(module, suffix):
    need(MODULE.fullmatch(module), "Invalid module name: " + str(module))
    return Path(module.replace(".", "/") + suffix)


def loader_parts(module, family):
    stem = module.rsplit(".", 1)[-1]
    loaded = {stem + suffix for suffix in (".olean", ".olean.server", ".olean.private")}
    metadata = {name + ".hash" for name in loaded}
    need(stem + ".olean" in family and set(family) <= loaded | metadata,
         "Unknown or missing native object family part: " + module)
    need(all(name[:-5] in family for name in set(family) & metadata),
         "Orphan Lake hash-cache entry: " + module)
    return {name: family[name] for name in sorted(set(family) & loaded)}


def derive_request(reviewed, report_path, report_bytes):
    need(reviewed["runtime_setup"]["mode"] == "same_run"
         and reviewed["runtime_setup"]["report"] is None,
         "Reviewed request must leave only its fresh setup receipt unresolved")
    need(report_path == "_run/runtime-setup/receipt.json", "Unexpected dynamic setup receipt path")
    derived = json.loads(json.dumps(reviewed))
    derived["runtime_setup"]["report"] = dict(path=report_path, **identity(report_bytes))
    return derived


def validate_cohort(report, canonical, chosen, quadrant_sha256, runtime, recipe, origin):
    need(report["schema"] == "e107-reviewed-canonical-cohort-v2"
         and all(report.get(k) is True for k in ("complete", "accepted",
             "coherent_single_stock_prefix", "stock_stage_accepted", "runtime_spec_compatible")),
         "Canonical stock cohort has no independent acceptance")
    need(report["quadrant_artifact_sha256"] == quadrant_sha256
         and report["runtime"] == runtime and report["runtime_recipe"] == recipe
         and report["origin_binding"] == origin, "Canonical cohort provenance differs")
    need(isinstance(origin, dict)
         and re.fullmatch(r"[0-9a-f]{64}", origin["archive_sha256"])
         and re.fullmatch(r"[0-9a-f]{64}", origin["summary_sha256"]),
         "Canonical original stock artifact is unbound")
    need(isinstance(report["stock_stage"], str) and bool(report["stock_stage"]),
         "Successful original stock stage is unnamed")
    expected = {name: {"source": canonical[name], "objects": chosen[name]["family"]}
                for name in canonical}
    need(report["canonical"] == expected, "Canonical cohort differs from selected six families")


def audit_source(request):
    quadrants, assembly = request["quadrants"], request["assembly"]
    names = [ROOT + ".main"] + [q["theorem"] for q in quadrants] + [assembly["theorem"]]
    examples = [(" → ".join([q["target"] for q in quadrants] + [TARGET]), ROOT + ".main")]
    examples += [(q["target"], q["theorem"]) for q in quadrants]
    examples += [(TARGET, assembly["theorem"])]
    lines = ["import " + assembly["module"], "",
             "/-! Exact registered H2 contracts; sess-20261214-0557-1754. -/", ""]
    lines += ["example : " + typ + " := " + term for typ, term in examples]
    lines += [""]
    for name in names:
        lines.extend(["#check " + name, "#print axioms " + name])
    return names, ("\n".join(lines) + "\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("request", "evidence", "artifacts", "formal", "lean_bin", "output"):
        parser.add_argument("--" + name.replace("_", "-"), type=Path, required=True)
    parser.add_argument("--runtime-setup-report",
                        help="Same-run relative receipt path; only this evidence identity is derived")
    args = parser.parse_args()
    evidence, artifacts, formal, lean_bin, output = [
        p.resolve() for p in (args.evidence, args.artifacts, args.formal, args.lean_bin, args.output)]
    need(not output.exists(), "Output directory must be new")
    output.mkdir(parents=True)
    result = {"schema": "e107-root-reuse-receipt-v1", "complete": False,
              "status": "PREPARATION_ONLY", "reused_imports_freshly_kernel_replayed": False,
              "upstream_official_checked": False, "publication_performed": False,
              "commands": [], "artifacts": [], "rebuild_required": [], "failure": None}
    opened = []
    try:
        request_bytes, verifier_bytes = args.request.read_bytes(), Path(__file__).read_bytes()
        controls = output / "provenance"
        controls.mkdir()
        (controls / "request.json").write_bytes(request_bytes)
        (controls / "reviewed-request.json").write_bytes(request_bytes)
        (controls / "root-reuse-check.py").write_bytes(verifier_bytes)
        result["controls"] = {"request": identity(request_bytes), "reviewed_request": identity(request_bytes),
                              "verifier": identity(verifier_bytes)}
        request = json.loads(request_bytes)
        need(request["schema"] == "e107-root-reuse-gate-v1", "Wrong request schema")
        if request.get("enabled") is not True:
            result["status"] = "DISABLED_UNBOUND"
            result["failure"] = "Inert request: missing peer bindings must be independently reviewed before enablement."
            return 2
        reviewed_request_bytes = request_bytes
        need(args.runtime_setup_report is not None, "Same-run setup receipt is unbound")
        setup_raw = local(evidence, args.runtime_setup_report).read_bytes()
        request = derive_request(request, args.runtime_setup_report, setup_raw)
        request_bytes = (json.dumps(request, indent=2, sort_keys=True) + "\n").encode()
        (controls / "request.json").write_bytes(request_bytes)
        derivation = {"schema": "e107-one-field-runtime-derivation-v1",
                      "reviewed_request": identity(reviewed_request_bytes),
                      "derived_request": identity(request_bytes),
                      "changed_json_paths": [["runtime_setup", "report"]],
                      "before": None, "after": request["runtime_setup"]["report"],
                      "proof_source_artifact_and_recipe_fields_unchanged": True}
        write_json(controls / "derivation.json", derivation)
        result["controls"]["request"] = identity(request_bytes)
        result["request_derivation"] = derivation
        need(request["target"] == TARGET and request["root"]["module"] == ROOT_MODULE,
             "Wrong registered H2 target or Root module")
        quadrants = request["quadrants"]
        need([q["index"] for q in quadrants] == [1, 2, 3, 4], "Require exactly four ordered quadrants")
        for q in quadrants:
            need(q["target"] == ROOT + ".H" + str(q["index"])
                 and MODULE.fullmatch(q["module"]) and MODULE.fullmatch(q["theorem"]),
                 "Unbound or incorrect exact quadrant identity")
        inventory = request["source_inventory"]
        pin(local(evidence, inventory["path"]).read_bytes(), inventory, "source inventory")
        result["source_inventory"] = dict(inventory, role="PLANNING_METADATA_ONLY",
            cross_mapped_to_native_exports=False)
        runtime = request["runtime"]
        for setting in ("LEAN_PATH", "LEAN_SYSROOT", "OMA_FC_TEMPLATE", "OMA_FC_SHARED_SOURCES", "OMA_CHECK_GIT_SOURCE"):
            need(not os.environ.get(setting), "Unexpected inherited verification setting: " + setting)

        def reviewed_file(spec, label):
            need(isinstance(spec, dict), "Unbound reviewed evidence: " + label)
            data = local(evidence, spec["path"]).read_bytes()
            pin(data, spec, label)
            return data

        setup = request["runtime_setup"]
        need(isinstance(setup, dict), "Trusted standard runtime setup evidence is unbound")
        setup_bytes = reviewed_file(setup["report"], "actual same-run runtime setup receipt")
        setup_report = json.loads(setup_bytes)
        recipe_bytes = reviewed_file(setup["recipe"], "reviewed runtime bootstrap recipe")
        own_run = {k: os.environ.get(k, "") for k in
                   ("GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA")}
        need(all(own_run.values()) and own_run["GITHUB_REPOSITORY"] == "tharunekam/math-work",
             "Missing actual hosted run identity")
        need(setup_report["schema"] == "e107-runtime-bootstrap-receipt-v1"
             and all(setup_report.get(k) is True for k in ("complete", "executed",
                 "official_archive_digest_verified", "original_formal_module_built"))
             and setup_report["independently_authenticated"] is False
             and setup_report["github"] == own_run
             and setup_report["reviewed_request"] == identity(reviewed_request_bytes),
             "Runtime setup is not the actual successful bootstrap for this request and run")
        need(setup_report["runtime"] == runtime
             and setup_report["lean_archive_sha256"] == runtime["lean_archive_sha256"]
             and setup_report["recipe"] == identity(recipe_bytes), "Runtime setup bindings differ")
        setup_commands = setup_report["commands"]
        need(isinstance(setup_commands, list) and bool(setup_commands),
             "Missing genuine runtime setup commands")
        setup_logs = controls / "runtime-setup"
        setup_logs.mkdir()
        for i, command in enumerate(setup_commands):
            need(command["completed"] is True and command["exit_code"] == 0
                 and isinstance(command["argv"], list) and bool(command["argv"]),
                 "Runtime setup command did not complete")
            for stream in ("stdout", "stderr"):
                data = reviewed_file(command[stream], "runtime setup " + stream)
                (setup_logs / (str(i) + "." + stream)).write_bytes(data)
        (setup_logs / "receipt.json").write_bytes(setup_bytes)
        (setup_logs / "bootstrap").write_bytes(recipe_bytes)
        result["runtime_setup"] = {"receipt": identity(setup_bytes), "recipe": identity(recipe_bytes),
            "commands": setup_commands, "boundary": "TRUSTED_STANDARD_RUNTIME",
            "github": own_run, "independently_authenticated": False,
            "runtime_object_forest_independently_replayed": False}
        result["github"] = own_run
        need(subprocess.check_output(["git", "-C", str(formal), "rev-parse", "HEAD"], text=True).strip()
             == runtime["commit"], "Wrong Formal Conjectures commit")
        need((formal / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1",
             "Wrong Lean toolchain")
        manifest = (formal / "lake-manifest.json").read_bytes()
        need(hashlib.sha256(manifest).hexdigest() == runtime["lake_manifest_sha256"],
             "Dependency lock changed")
        for package in json.loads(manifest)["packages"]:
            package_root = formal / ".lake/packages" / package["name"]
            need(subprocess.check_output(["git", "-C", str(package_root), "rev-parse", "HEAD"], text=True).strip()
                 == package["rev"], "Package revision differs: " + package["name"])
            need(subprocess.check_output(["git", "-C", str(package_root), "diff", "--name-only", "HEAD", "--"]) == b"",
                 "Tracked package source was modified: " + package["name"])
        lean, kernel, lake = [lean_bin / n for n in ("lean", "leanchecker", "lake")]
        for path, key in ((lean, "compiler_sha256"), (kernel, "leanchecker_sha256"), (lake, "lake_sha256")):
            need(hashlib.sha256(path.read_bytes()).hexdigest() == runtime[key], "Runtime executable differs")
        need(subprocess.check_output(["git", "-C", str(formal), "diff", "--name-only", "HEAD", "--"]) == b"",
             "Tracked Formal Conjectures source was modified")
        result["runtime"] = runtime

        # An export descriptor binds actual ZIP members to an already authenticated
        # result record. It is a portable index, never proof evidence by itself.
        exports, receipts = {}, {}
        for q in quadrants:
            a = q["artifact"]
            report = q["acceptance_report"]
            raw_report = local(evidence, report["path"]).read_bytes()
            pin(raw_report, report, "independent quadrant acceptance report")
            accepted_report = json.loads(raw_report)
            need(pointer(accepted_report, report["accepted_pointer"]) is True,
                 "Peer's independent reader did not accept the exact result")
            need(pointer(accepted_report, report["artifact_sha256_pointer"]) == a["sha256"],
                 "Independent acceptance report is for a different artifact")
            folder = artifacts / ("quadrant" + str(q["index"]))
            run, jobs, meta = [read_json(local(folder, x)) for x in ("run.json", "jobs.json", "artifact.json")]
            need(run["id"] == a["run_id"] and run["run_attempt"] == a["attempt"]
                 and run["head_sha"] == a["head_sha"] and run["workflow_id"] == a["workflow_id"]
                 and run["status"] == "completed" and run["conclusion"] == "success",
                 "Wrong or nonterminal quadrant workflow")
            job = [j for j in jobs["jobs"] if j["id"] == a["job_id"]]
            need(len(job) == 1 and job[0]["run_id"] == a["run_id"]
                 and job[0]["status"] == "completed" and job[0]["conclusion"] == "success",
                 "Wrong or unsuccessful quadrant job")
            need(meta["id"] == a["artifact_id"] and meta["name"] == a["name"]
                 and meta["expired"] is False and meta["size_in_bytes"] == a["bytes"]
                 and meta["digest"] == "sha256:" + a["sha256"]
                 and meta["workflow_run"]["id"] == a["run_id"]
                 and meta["workflow_run"]["head_sha"] == a["head_sha"], "Artifact API identity mismatch")
            archive_path = local(folder, "artifact.zip")
            need(archive_path.stat().st_size == a["bytes"], "Artifact size differs")
            digest = hashlib.sha256()
            with archive_path.open("rb") as stream:
                for block in iter(lambda: stream.read(1024 * 1024), b""):
                    digest.update(block)
            need(digest.hexdigest() == a["sha256"], "Original ZIP digest differs")
            archive = zipfile.ZipFile(archive_path)
            opened.append(archive)
            names = archive.namelist()
            need(len(names) == len(set(names)), "Duplicate ZIP member")
            for entry in archive.infolist():
                relative(entry.filename)
                need(not stat.S_ISLNK(entry.external_attr >> 16), "Symlink ZIP member")

            def member(name, expected):
                info = archive.getinfo(name)
                need(not info.is_dir() and info.file_size == expected["bytes"], "Wrong ZIP member size")
                data = archive.read(info)
                pin(data, expected, name)
                return data

            receipt = q["receipt"]
            raw_receipt = member(receipt["member"], receipt)
            saved = json.loads(raw_receipt)
            receipts[q["index"]] = saved
            need(pointer(saved, receipt["complete_pointer"]) is True, "Quadrant receipt is incomplete")
            need(str(saved["github_run_id"]) == str(a["run_id"])
                 and str(saved["github_run_attempt"]) == str(a["attempt"])
                 and saved["github_sha"] == a["head_sha"], "Receipt belongs to a different actual run")
            need(saved["runtime"] == q["receipt_runtime"], "Quadrant runtime receipt differs")
            need(saved["runtime"]["compiler_sha256"] == runtime["compiler_sha256"]
                 and saved["runtime"]["leanchecker_sha256"] == runtime["leanchecker_sha256"]
                 and saved["runtime"]["formal_commit"] == runtime["commit"]
                 and saved["runtime"]["mathlib_commit"] == runtime["mathlib_commit"]
                 and saved["runtime"]["lake_sha256"] == runtime["lake_sha256"]
                 and saved["runtime"]["lake_manifest_sha256"] == runtime["lake_manifest_sha256"],
                 "Quadrant uses a different trusted runtime")
            seen = set()
            for row in q["exports"]:
                module = row["module"]
                module_path(module, ".olean")
                need(module not in seen, "Duplicate exported module")
                seen.add(module)
                record = pointer(saved, row["record_pointer"])
                src = row["source"]
                if "member" in src:
                    source_bytes = member(src["member"], src)
                else:
                    source_bytes = reviewed_file(src, "immutable reused Lean source")
                need(record["source"] == {k: src[k] for k in ("bytes", "sha256", "git_blob")},
                     "Source export is not the authenticated native source")
                family = {name: {k: obj[k] for k in ("bytes", "sha256", "git_blob")}
                          for name, obj in row["objects"].items()}
                need(record["objects"] == family, "Export differs from original complete binary family")
                primary_name = module.rsplit(".", 1)[-1] + ".olean"
                need(primary_name in family, "Missing primary object")
                family_dir = str(PurePosixPath(row["objects"][primary_name]["member"]).parent)
                stem = module.rsplit(".", 1)[-1]
                forbidden_ir = {str(PurePosixPath(family_dir) / (stem + suffix))
                                for suffix in (".ir", ".ir.sig", ".ir.hash", ".ir.sig.hash")}
                need(not set(names) & forbidden_ir, "Unreviewed adjacent native IR objects: " + module)
                actual_family = {n for n in names if str(PurePosixPath(n).parent) == family_dir
                                 and PurePosixPath(n).name.startswith(primary_name)}
                need(actual_family == {obj["member"] for obj in row["objects"].values()},
                     "Incomplete native object-sidecar inventory")
                for name, obj in row["objects"].items():
                    need(name.startswith(primary_name) and PurePosixPath(obj["member"]).name == name,
                         "Wrong object member name")
                    member(obj["member"], obj)
                loaded = loader_parts(module, family)
                imports = re.findall(r"^import ([^\s]+)\s*$", source_bytes.decode("utf-8"), re.M)
                need(imports == row["imports"], "Actual source imports differ")
                canonical = row.get("canonical_seed") is True
                if canonical:
                    need(module in request["canonical"], "Unapproved canonical seed")
                    need(record["source"] == request["canonical"][module], "Canonical source changed")
                else:
                    need(set(record["imports"]) == set(imports), "Candidate import record is incomplete")
                    if row.get("record_kind") == "accepted_quadrant_reuse":
                        group = row["origin_group"]
                        need(row["record_pointer"] == ["prerequisites", group, "selected_modules", module]
                             and row["selection_pointer"] == ["reused_modules", module],
                             "Reused record pointers are not the actual quadrant provenance")
                        selection = pointer(saved, row["selection_pointer"])
                        need(selection["group"] == group and selection["objects"] == family,
                             "Quadrant did not select this original native family")
                    else:
                        need(record["complete"] is True, "Fresh native record is incomplete")
                row = dict(row, family=family, loader_parts=loaded, imported=record.get("imports", {}),
                           source_bytes=source_bytes, archive_index=len(opened) - 1, quadrant=q["index"])
                exports.setdefault(module, []).append(row)
            need(q["module"] in seen, "Quadrant's conclusion module is absent")
            actual_source = exports[q["module"]][-1]["source"]
            need(all(actual_source[k] == q["source"][k] for k in ("bytes", "sha256", "git_blob")),
                 "Quadrant source differs from the exact peer checkpoint")
            result["artifacts"].append(dict(a, index=q["index"], imports_reused=True))

        chosen = {name: rows[0] for name, rows in exports.items()}
        need(len(chosen) == request["expected_reused_module_count"] == 73,
             "Unexpected transitive module inventory")
        need(set(request["canonical"]) <= set(chosen) and len(request["canonical"]) == 6,
             "Missing canonical prefix")
        cohort = request["canonical_cohort"]
        need(isinstance(cohort, dict), "Single accepted canonical stock cohort is unbound")
        cohort_bytes = reviewed_file(cohort["report"], "canonical stock cohort acceptance")
        cohort_q = cohort["quadrant_index"]
        need(cohort_q in receipts
             and all(chosen[name].get("canonical_seed") is True
                     and chosen[name]["quadrant"] == cohort_q for name in request["canonical"]),
             "Canonical objects were mixed across quadrant artifacts")
        origin = pointer(receipts[cohort_q], cohort["origin_binding_pointer"])
        validate_cohort(json.loads(cohort_bytes), request["canonical"], chosen,
                        quadrants[cohort_q - 1]["artifact"]["sha256"],
                        runtime, identity(recipe_bytes), origin)
        (controls / "canonical-cohort.json").write_bytes(cohort_bytes)
        result["canonical_cohort"] = {"report": identity(cohort_bytes), "quadrant_index": cohort_q,
            "canonical_native_import_edges_available": False,
            "basis": "ONE_AUTHENTICATED_SUCCESSFUL_STOCK_PREFIX_AND_TRUSTED_RUNTIME"}
        need(all(chosen[ROOT_MODULE]["source"][k] == request["root"][k]
                 for k in ("bytes", "sha256", "git_blob")), "Wrong repaired Root source")
        roots = [q["module"] for q in quadrants]
        reachable, pending = set(), list(roots)
        while pending:
            name = pending.pop()
            if name in reachable:
                continue
            need(name in chosen, "Missing imported candidate module: " + name)
            reachable.add(name)
            row = chosen[name]
            for dep in row["imports"]:
                if dep in chosen:
                    pending.append(dep)
                else:
                    need(row.get("canonical_seed") is True
                         and dep.startswith(("FormalConjectures.", "Mathlib.")),
                         "Unbound candidate import: " + dep)
        need(reachable == set(chosen), "Unexpected unreachable module export")

        rebuild = {}
        result["discarded_incompatible_families"] = []
        result["metadata_only_family_differences"] = []
        for name, rows in exports.items():
            base = chosen[name]
            for row in rows:
                need({k: row["source"][k] for k in ("bytes", "sha256", "git_blob")}
                     == {k: base["source"][k] for k in ("bytes", "sha256", "git_blob")}
                     and row["imports"] == base["imports"], "Conflicting immutable source: " + name)
                if row["family"] != base["family"]:
                    difference = {"module": name, "quadrant": row["quadrant"],
                                  "chosen_quadrant": base["quadrant"],
                                  "original_full_family": row["family"], "chosen_full_family": base["family"]}
                    if row["loader_parts"] == base["loader_parts"]:
                        result["metadata_only_family_differences"].append(dict(kind="duplicate_export", **difference))
                    else:
                        result["discarded_incompatible_families"].append(difference)
            if base.get("canonical_seed") is True:
                continue  # The separately accepted single stock cohort supplies this boundary.
            for dep, binding in base["imported"].items():
                need(dep in chosen, "Unbound native direct import")
                if loader_parts(dep, binding["objects"]) != chosen[dep]["loader_parts"]:
                    rebuild.setdefault(name, []).append("Direct import binary family differs: " + dep)
                elif binding["objects"] != chosen[dep]["family"]:
                    result["metadata_only_family_differences"].append(
                        {"kind": "direct_import", "module": name, "dependency": dep,
                         "original_full_family": binding["objects"],
                         "chosen_full_family": chosen[dep]["family"]})
        changed = True
        while changed:
            changed = False
            for name, row in chosen.items():
                if name not in rebuild and any(dep in rebuild for dep in row["imports"]):
                    rebuild[name] = ["Depends on a module requiring coherent rebuild"]
                    changed = True
        if rebuild:
            result["status"] = "REBUILD_REQUIRED"
            result["rebuild_required"] = [{"module": name, "source": chosen[name]["source"], "reasons": why}
                                          for name, why in sorted(rebuild.items())]
            return 3

        # Install only the authenticated reachable closure into one fresh prefix.
        build = output / "native/build"
        build.mkdir(parents=True)
        for name, row in chosen.items():
            archive = opened[row["archive_index"]]
            destination = build / module_path(name, ".lean")
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(row["source_bytes"])
            for basename, obj in row["objects"].items():
                (destination.parent / basename).write_bytes(archive.read(obj["member"]))
        result["reused_modules"] = {name: {"source": row["source"], "objects": row["family"],
                                                   "quadrant": row["quadrant"], "fresh_replay": False}
                                    for name, row in chosen.items()}
        search = subprocess.check_output([str(lake), "env", "printenv", "LEAN_PATH"],
                                         cwd=formal, text=True).strip()
        roots = [build] + [(formal / p).resolve() for p in search.split(os.pathsep) if p]
        roots.append(lean_bin.parent / "lib/lean")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)), LEAN_NUM_THREADS="1",
                   MALLOC_ARENA_MAX="1")
        result["native_search_roots"] = [str(p) for p in roots]
        assembly, audit = request["assembly"], request["audit"]
        need(assembly["module"] != audit["module"]
             and all(s["module"] not in chosen for s in (assembly, audit)), "New module collision")
        names, audit_bytes = audit_source(request)
        need(local(evidence, audit["source_path"]).read_bytes() == audit_bytes,
             "Audit source is not the exact generated public contract")
        need(MODULE.fullmatch(assembly["theorem"]), "Invalid final theorem name")
        result["new_modules"] = {}

        def invoke(label, argv):
            raw = output / "raw"
            raw.mkdir(exist_ok=True)
            out, err = raw / (label + ".stdout"), raw / (label + ".stderr")
            start = time.monotonic()
            command = ["timeout", "--kill-after=30s", "1800s"] + argv
            with out.open("wb") as stdout, err.open("wb") as stderr:
                proc = subprocess.run(command, cwd=build, env=env, stdout=stdout, stderr=stderr)
            record = {"label": label, "argv": argv, "executed_argv": command, "cwd": str(build),
                      "exit_code": proc.returncode, "seconds": time.monotonic() - start,
                      "stdout": identity(out.read_bytes()), "stderr": identity(err.read_bytes())}
            result["commands"].append(record)
            write_json(raw / (label + ".json"), record)
            need(proc.returncode == 0, "Command failed: " + label)
            return out.read_bytes(), err.read_bytes()

        for spec in (assembly, audit):
            source_bytes = local(evidence, spec["source_path"]).read_bytes()
            pin(source_bytes, spec, spec["source_path"])
            expected_imports = [q["module"] for q in quadrants] if spec is assembly else [assembly["module"]]
            need(re.findall(r"^import ([^\s]+)\s*$", source_bytes.decode(), re.M) == expected_imports,
                 "New module import list differs")
            source = build / module_path(spec["module"], ".lean")
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes(source_bytes)
            primary = source.with_suffix(".olean")
            need(not list(primary.parent.glob(primary.stem + ".olean*")), "New object already exists")
            out, err = invoke(spec["module"] + "-compiler",
                              [str(lean), *FLAGS, "-o", str(primary.relative_to(build)),
                               str(source.relative_to(build))])
            need(err == b"", "Compiler stderr is nonempty")
            messages = [json.loads(line) for line in out.decode().splitlines() if line.strip()]
            need(all(m.get("severity") == "information" for m in messages), "Non-information diagnostic")
            reports = []
            if spec is assembly:
                need(not messages, "Assembly emitted unexpected diagnostics")
            else:
                positions = {line.removeprefix("#print axioms "): i
                             for i, line in enumerate(audit_bytes.decode().splitlines(), 1)
                             if line.startswith("#print axioms ")}
                for message in messages:
                    match = re.fullmatch(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                                         str(message.get("data", "")).strip())
                    if match:
                        name = match.group(1)
                        axioms = [s.strip() for s in (match.group(2) or "").split(",") if s.strip()]
                        need(name in positions and set(axioms) <= ALLOWED
                             and Path(message.get("fileName", "")).name == source.name
                             and message.get("pos", {}).get("line") == positions[name]
                             and message.get("pos", {}).get("column") == 0, "Invalid positioned axiom report")
                        reports.append({"name": name, "axioms": axioms, "message": message})
                need([r["name"] for r in reports] == names and len(messages) == 12,
                     "Missing literal-type/ordered-axiom diagnostics")
            objects = {p.name: identity(p.read_bytes()) for p in sorted(primary.parent.glob(primary.stem + ".olean*"))}
            need(primary.name in objects and primary.read_bytes()[:5] == b"olean", "Missing genuine new object")
            out, err = invoke(spec["module"] + "-kernel", [str(kernel), "-v", spec["module"]])
            need(err == b"" and out.decode().strip() == "replaying " + spec["module"],
                 "Unexpected independent candidate-kernel output")
            need(objects == {p.name: identity(p.read_bytes()) for p in sorted(primary.parent.glob(primary.stem + ".olean*"))},
                 "New object changed during kernel replay")
            result["new_modules"][spec["module"]] = {"source": identity(source_bytes), "objects": objects,
                                                       "axiom_reports": reports, "fresh_candidate_replay": True}
        for name, row in chosen.items():
            base = (build / module_path(name, ".olean")).parent
            need(row["family"] == {filename: identity((base / filename).read_bytes()) for filename in row["family"]},
                 "Reused import mutated")
        need(len(result["commands"]) == 4, "Wrong new-module compiler/kernel command count")
        need((formal / "lake-manifest.json").read_bytes() == manifest, "Runtime lock changed during checking")
        for path, key in ((lean, "compiler_sha256"), (kernel, "leanchecker_sha256"), (lake, "lake_sha256")):
            need(hashlib.sha256(path.read_bytes()).hexdigest() == runtime[key], "Runtime executable changed")
        for name, row in chosen.items():
            pin((build / module_path(name, ".lean")).read_bytes(), row["source"], "Reused source after checking")
        result.update(complete=True, status="NATIVE_REGISTERED_H2_ACCEPTED",
                      exact_type_examples=6, ordered_axiom_reports=6, registered_H2_native_proved=True)
        return 0
    except Exception as error:
        result["failure"] = str(error)
        result["status"] = "REJECTED_OR_INCOMPLETE"
        return 1
    finally:
        for archive in opened:
            archive.close()
        write_json(output / "result.json", result)
        print(json.dumps({k: result[k] for k in ("complete", "status", "failure")}, sort_keys=True))


if __name__ == "__main__":
    raise SystemExit(main())
