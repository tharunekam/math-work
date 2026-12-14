#!/usr/bin/env python3
"""Inert E107 registered-H2 assembly gate; never substitutes for upstream acceptance.

Reuse eleven original authenticated group artifacts and their actual summary records.
Check the exact 75-module graph, then strictly compile and independently replay
four existing quadrant closures and the two owned root modules. The 69 imported
modules remain reused, not freshly replayed. The shipped request is disabled.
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
GROUP_IDS = (0, 163, 256, 366, 376, 434, 512, 657, 716, 768, 883)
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


def validate_cohort(accepted_report, canonical, chosen, provider, summary, stage):
    """Bind actual original-summary fields, without an invented origin receipt."""
    group = provider["group"]
    origin = {"archive_sha256": accepted_report["artifact_sha256"],
              "summary_sha256": accepted_report["summary_sha256"]}
    need(accepted_report["complete"] is True
         and accepted_report["group" + str(group) + "_closed"] is True
         and origin == {"archive_sha256": provider["artifact"]["sha256"],
                        "summary_sha256": provider["receipt"]["sha256"]},
         "Canonical original artifact/summary is not independently authenticated")
    need(isinstance(stage, str) and bool(stage), "Successful stock stage is unnamed")
    stock = summary["stock"][stage]
    need(stock["accepted"] is True and stock["verdict"]["verdict"] == "accepted"
         and stock["verdict"]["ok"] is True
         and stock["command"]["completed"] is True and stock["command"]["exit_code"] == 0,
         "Canonical stock stage was not actually accepted")
    need(set(stock["ancestor_modules"]) == set(canonical),
         "Stock stage does not bind the exact six canonical ancestors")
    for name in canonical:
        native = summary["native_canonical_inputs"][name]
        original = stock["modules"][name]
        need(native["source"] == original["source"] == canonical[name]
             and native["objects"] == original["objects"] == chosen[name]["family"]
             and chosen[name]["group"] == group,
             "Canonical family is not the single original stock/native cohort: " + name)
    return origin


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
    result = {"schema": "e107-root-group-reuse-receipt-v1", "complete": False,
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
        (controls / "root-group-check.py").write_bytes(verifier_bytes)
        result["controls"] = {"request": identity(request_bytes), "reviewed_request": identity(request_bytes),
                              "verifier": identity(verifier_bytes)}
        request = json.loads(request_bytes)
        need(request["schema"] == "e107-root-group-reuse-gate-v1", "Wrong request schema")
        if request.get("enabled") is not True:
            result["status"] = "DISABLED_UNBOUND"
            result["failure"] = "Inert request: original group bindings and runtime setup must be reviewed before enablement."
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
        groups = request["groups"]
        need([g["group"] for g in groups] == list(GROUP_IDS),
             "Require exactly eleven ordered original group providers")
        need([q["index"] for q in quadrants] == [1, 2, 3, 4], "Require exactly four ordered quadrants")
        for q in quadrants:
            need(q["target"] == ROOT + ".H" + str(q["index"])
                 and MODULE.fullmatch(q["module"]) and MODULE.fullmatch(q["theorem"]),
                 "Unbound or incorrect exact quadrant identity")
        inventory = request["source_inventory"]
        pin(local(evidence, inventory["path"]).read_bytes(), inventory, "source inventory")
        result["source_inventory"] = dict(inventory, role="PLANNING_METADATA_ONLY",
            cross_mapped_to_native_exports=False)
        graph_spec = request["source_graph"]
        graph_bytes = local(evidence, graph_spec["path"]).read_bytes()
        pin(graph_bytes, graph_spec, "exact original 75-module source graph")
        graph = json.loads(graph_bytes)
        need(graph["schema"] == "e107-registered-h2-source-graph-v1"
             and graph["target"] == TARGET and graph["theorem"] == request["assembly"]["theorem"],
             "Wrong source graph contract")
        graph_rows = {row["module"]: row for row in graph["modules"]}
        need(len(graph_rows) == len(graph["modules"]) == 75, "Wrong complete source graph inventory")
        quadrant_specs = [dict(q["source"], module=q["module"],
                              source_path=q["source"]["path"]) for q in quadrants]
        new_specs = quadrant_specs + [request["assembly"], request["audit"]]
        new_names = {spec["module"] for spec in new_specs}
        need(len(new_names) == 6, "New compilation inventory differs")
        for spec in new_specs:
            row = graph_rows[spec["module"]]
            need(all(row[k] == spec[k] for k in ("bytes", "sha256", "git_blob"))
                 and row["source_path"] == spec["source_path"], "New source differs from pinned graph")
        (controls / "source-graph.json").write_bytes(graph_bytes)
        result["source_graph"] = dict(graph_spec, modules=75, new_modules=6, reused_modules=69)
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
        exports, receipts, accepted_reports = {}, {}, {}
        for provider in groups:
            a = provider["artifact"]
            report = provider["acceptance_report"]
            raw_report = local(evidence, report["path"]).read_bytes()
            pin(raw_report, report, "independent group acceptance report")
            accepted_report = json.loads(raw_report)
            need(pointer(accepted_report, report["accepted_pointer"]) is True,
                 "Peer's independent reader did not accept the exact result")
            need(pointer(accepted_report, report["artifact_sha256_pointer"]) == a["sha256"],
                 "Independent acceptance report is for a different artifact")
            folder = artifacts / ("group" + str(provider["group"]))
            run, jobs, meta = [read_json(local(folder, x)) for x in ("run.json", "jobs.json", "artifact.json")]
            need(run["id"] == a["run_id"] and run["run_attempt"] == a["attempt"]
                 and run["head_sha"] == a["head_sha"] and run["workflow_id"] == a["workflow_id"]
                 and run["status"] == "completed" and run["conclusion"] == "success",
                 "Wrong or nonterminal group workflow")
            job = [j for j in jobs["jobs"] if j["id"] == a["job_id"]]
            need(len(job) == 1 and job[0]["run_id"] == a["run_id"]
                 and job[0]["status"] == "completed" and job[0]["conclusion"] == "success",
                 "Wrong or unsuccessful group job")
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

            receipt = provider["receipt"]
            raw_receipt = member(receipt["member"], receipt)
            saved = json.loads(raw_receipt)
            receipts[provider["group"]] = saved
            accepted_reports[provider["group"]] = accepted_report
            need(accepted_report["complete"] is True
                 and accepted_report["group" + str(provider["group"]) + "_closed"] is True
                 and accepted_report["artifact_sha256"] == a["sha256"]
                 and accepted_report["summary_sha256"] == receipt["sha256"],
                 "Original group acceptance report identities differ")
            need(saved["stock_sequence_accepted"] is True
                 and saved["strict_native_sequence_accepted"] is True
                 and saved["group" + str(provider["group"]) + "_closed"] is True,
                 "Original stock/native group sequence was not accepted")
            need(pointer(saved, receipt["complete_pointer"]) is True, "Group receipt is incomplete")
            need(str(saved["github_run_id"]) == str(a["run_id"])
                 and str(saved["github_run_attempt"]) == str(a["attempt"])
                 and saved["github_sha"] == a["head_sha"], "Receipt belongs to a different actual run")
            need(saved["runtime"] == provider["receipt_runtime"], "Group runtime receipt differs")
            need(saved["runtime"]["compiler_sha256"] == runtime["compiler_sha256"]
                 and saved["runtime"]["leanchecker_sha256"] == runtime["leanchecker_sha256"]
                 and saved["runtime"]["formal_commit"] == runtime["commit"]
                 and saved["runtime"]["mathlib_commit"] == runtime["mathlib_commit"]
                 and saved["runtime"]["lake_sha256"] == runtime["lake_sha256"]
                 and saved["runtime"]["lake_manifest_sha256"] == runtime["lake_manifest_sha256"],
                 "Group uses a different trusted runtime")
            seen = set()
            for row in provider["exports"]:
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
                expected = graph_rows[module]
                need(all(src[k] == expected[k] for k in ("bytes", "sha256", "git_blob"))
                     and imports == expected["imports"], "Export differs from exact graph source")
                canonical = row.get("canonical_seed") is True
                if canonical:
                    need(module in request["canonical"]
                         and row["record_pointer"] == ["native_canonical_inputs", module],
                         "Canonical pointer is not the original summary record")
                    need(record["source"] == request["canonical"][module], "Canonical source changed")
                else:
                    need(row["record_pointer"] == ["native", module]
                         and set(record["imports"]) == set(imports),
                         "Original candidate native record is incomplete")
                    need(record["complete"] is True
                         and all(record[k]["completed"] is True and record[k]["exit_code"] == 0
                                 for k in ("compiler", "kernel")),
                         "Original candidate compiler/kernel record was not accepted")
                row = dict(row, family=family, loader_parts=loaded, imported=record.get("imports", {}),
                           source_bytes=source_bytes, archive_index=len(opened) - 1, group=provider["group"])
                exports.setdefault(module, []).append(row)
            need(provider["module"] in seen, "Group conclusion module is absent")
            actual_source = exports[provider["module"]][-1]["source"]
            need(all(actual_source[k] == provider["source"][k] for k in ("bytes", "sha256", "git_blob")),
                 "Group source differs from its exact peer checkpoint")
            result["artifacts"].append(dict(a, group=provider["group"], imports_reused=True))

        cohort = request["canonical_cohort"]
        need(isinstance(cohort, dict) and cohort["group"] in GROUP_IDS,
             "Single accepted original canonical cohort is unbound")
        cohort_group = cohort["group"]
        chosen = {}
        for name, rows in exports.items():
            eligible = [row for row in rows if name not in request["canonical"]
                        or row["group"] == cohort_group]
            need(bool(eligible), "Selected original cohort is missing a canonical module")
            chosen[name] = eligible[0]
        need(len(chosen) == request["expected_reused_module_count"] == 69
             and set(chosen) == set(graph_rows) - new_names,
             "Unexpected transitive reused-module inventory")
        need(set(request["canonical"]) <= set(chosen) and len(request["canonical"]) == 6
             and all(chosen[name].get("canonical_seed") is True for name in request["canonical"]),
             "Missing original canonical prefix")
        cohort_provider = next(g for g in groups if g["group"] == cohort_group)
        origin = validate_cohort(accepted_reports[cohort_group], request["canonical"], chosen,
                                 cohort_provider, receipts[cohort_group], cohort["stock_stage"])
        result["canonical_cohort"] = {"group": cohort_group, "origin_binding": origin,
            "acceptance_report": cohort_provider["acceptance_report"],
            "canonical_native_import_edges_available": False,
            "basis": "ONE_AUTHENTICATED_ORIGINAL_STOCK_NATIVE_PREFIX_AND_TRUSTED_RUNTIME"}
        need(all(chosen[ROOT_MODULE]["source"][k] == request["root"][k]
                 for k in ("bytes", "sha256", "git_blob")), "Wrong repaired Root source")
        reachable, pending = set(), [request["audit"]["module"]]
        while pending:
            name = pending.pop()
            if name in reachable:
                continue
            need(name in graph_rows, "Missing source graph module: " + name)
            reachable.add(name)
            for dep in graph_rows[name]["imports"]:
                if dep in graph_rows:
                    pending.append(dep)
                else:
                    need(name in request["canonical"] and dep in graph["runtime_boundary"],
                         "Unbound source graph import: " + dep)
        need(reachable == set(graph_rows), "Unexpected unreachable source graph export")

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
                    difference = {"module": name, "group": row["group"],
                                  "chosen_group": base["group"],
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
                                                   "group": row["group"], "fresh_replay": False}
                                    for name, row in chosen.items()}
        search = subprocess.check_output([str(lake), "env", "printenv", "LEAN_PATH"],
                                         cwd=formal, text=True).strip()
        roots = [build] + [(formal / p).resolve() for p in search.split(os.pathsep) if p]
        roots.append(lean_bin.parent / "lib/lean")
        env = dict(os.environ, PATH=str(lean_bin) + os.pathsep + os.environ.get("PATH", ""),
                   LEAN_PATH=os.pathsep.join(map(str, roots)), LEAN_NUM_THREADS="1",
                   MALLOC_ARENA_MAX="1")
        result["native_search_roots"] = [str(p) for p in roots]
        assembly, audit = request["assembly"], request["audit"]
        need(all(spec["module"] not in chosen for spec in new_specs), "New module collision")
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

        for spec in new_specs:
            source_bytes = local(evidence, spec["source_path"]).read_bytes()
            pin(source_bytes, spec, spec["source_path"])
            expected_imports = graph_rows[spec["module"]]["imports"]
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
            if spec is not audit:
                need(not messages, "New quadrant/root closure emitted unexpected diagnostics")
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
        need(len(result["commands"]) == 12, "Wrong new-module compiler/kernel command count")
        need((formal / "lake-manifest.json").read_bytes() == manifest, "Runtime lock changed during checking")
        for path, key in ((lean, "compiler_sha256"), (kernel, "leanchecker_sha256"), (lake, "lake_sha256")):
            need(hashlib.sha256(path.read_bytes()).hexdigest() == runtime[key], "Runtime executable changed")
        for name, row in chosen.items():
            pin((build / module_path(name, ".lean")).read_bytes(), row["source"], "Reused source after checking")
        result.update(complete=True, status="NATIVE_REGISTERED_H2_ACCEPTED",
                      exact_type_examples=6, ordered_axiom_reports=6, fresh_modules=6,
                      registered_H2_native_proved=True)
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
