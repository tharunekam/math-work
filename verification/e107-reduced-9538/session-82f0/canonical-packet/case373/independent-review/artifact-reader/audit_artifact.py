"""Authenticate the recorded E107 canonical prototype run, without rerunning Lean.

Require independent final GitHub run/job/artifact metadata and the immutable
reviewed harness sources. Stream ZIP hashes and retain only compact text.
Actions success, source text, or a standalone printed theorem is insufficient.
"""
import argparse
from datetime import datetime, timezone
import gzip
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import zipfile


RUN = 48942979994
ATTEMPT = 1
HEAD = "0441ed776c053db294c617203e41fa13f69db518"
WORKFLOW = 450800285
JOB = 150532116969
SESSION = "sess-20261211-2255-82f0"
BRANCH = "swarm/problem-Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
PINS = {
    "source-check.py": "40d18071547cd1cf5dd71e2107dda8015dfd65e9f750f21d62ae901dd120003a",
    "source-request.json": "65309ae382eef5a95a51cda268aa56441247b023c744217fe795bea60a732795",
    "source-workflow.yml": "84a72851bb8b2871153a729846e1bf68f495c1a5a3e2a6ae2ec903af0436bbc5",
    "formal-lakefile.toml": "738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c",
}
STRICT_FLAGS = ["--root=.", "-j1", "-M24000", "-DElab.async=false",
                "-DwarningAsError=true", "-DautoImplicit=false",
                "-DrelaxedAutoImplicit=false", "--json"]
checks = 0


def need(condition, message):
    global checks
    checks += 1
    if not condition:
        raise ValueError(message)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def fp_bytes(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def pin_of(row):
    return {k: row[k] for k in ("bytes", "git_blob", "sha256")}


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def expected_audit(request):
    audit = request["audit"]
    lines = ["import " + request["stages"][3]["module"], "",
             "/-! Exact canonical root, quadrant, intermediate, and case373 leaf contracts. -/", ""]
    lines.extend("example : " + row["type"] + " := " + row["term"] for row in audit["examples"])
    lines.append("")
    for name in audit["axiom_names"]:
        lines.extend(["#check " + name, "#print axioms " + name])
    return ("\n".join(lines) + "\n").encode()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("zip", type=Path)
    cli.add_argument("--metadata", type=Path, required=True,
                     help="Directory with direct run-final.json, jobs-final.json, artifact.json API objects")
    cli.add_argument("--sources", type=Path, default=Path(__file__).resolve().parent)
    cli.add_argument("--report", type=Path)
    cli.add_argument("--text-output", type=Path)
    args = cli.parse_args()
    report_path = args.report or args.metadata / "independent-audit.json"
    text_output = args.text_output or args.metadata / "authenticated-text"
    report = {
        "schema": "e107-case373-independent-artifact-audit-v1",
        "observed_utc": datetime.now(timezone.utc).isoformat(),
        "auditor_sha256": digest(Path(__file__).resolve()),
        "run_id": RUN, "attempt": ATTEMPT, "head_sha": HEAD, "job_id": JOB,
        "external_artifact_authenticated": False, "complete": False,
        "stock_sequence_accepted": False, "strict_native_sequence_accepted": False,
        "new_lean_execution": False, "root_problem_proved": False,
        "all_990_canonical_leaves_proved": False, "publication_performed": False,
        "failure": None,
    }
    try:
        metadata = {}
        for name in ("run-final.json", "jobs-final.json", "artifact.json"):
            metadata[name] = json.loads((args.metadata / name).read_bytes())
        report["metadata_sha256"] = {n: digest(args.metadata / n) for n in metadata}
        run, jobs, artifact = (metadata[n] for n in ("run-final.json", "jobs-final.json", "artifact.json"))
        need(run["id"] == RUN and run["run_attempt"] == ATTEMPT and run["head_sha"] == HEAD,
             "Actual run/attempt/head differs")
        need(run["workflow_id"] == WORKFLOW and run["event"] == "push"
             and run["repository"]["full_name"] == "tharunekam/math-work"
             and run["head_branch"] == BRANCH, "Wrong source workflow/branch")
        need(run["status"] == "completed", "Actual run is not complete")
        matches = [j for j in jobs["jobs"] if j["id"] == JOB and j["name"] == "case373-stock-and-native"]
        need(len(matches) == 1 and len(jobs["jobs"]) == 1, "Wrong or incomplete job inventory")
        job = matches[0]
        need(job["run_id"] == RUN and job["status"] == "completed", "Actual job is not complete")
        for field, value in (("head_sha", HEAD), ("run_attempt", ATTEMPT)):
            if field in job:
                need(job[field] == value, "Actual job origin differs")
        need(artifact["name"] == f"e107-packet-case373-82f0-{RUN}-{ATTEMPT}"
             and artifact["expired"] is False, "Wrong or expired artifact")
        origin = artifact["workflow_run"]
        need(origin["id"] == RUN and origin["head_sha"] == HEAD and origin["head_branch"] == BRANCH,
             "Artifact origin differs")
        zip_sha = digest(args.zip)
        need(artifact["digest"] == "sha256:" + zip_sha
             and artifact["size_in_bytes"] == args.zip.stat().st_size, "ZIP/API digest or size mismatch")
        report.update(external_artifact_authenticated=True, artifact_id=artifact["id"],
                      artifact_sha256=zip_sha, artifact_bytes=args.zip.stat().st_size,
                      run_conclusion=run["conclusion"], job_conclusion=job["conclusion"])
        for name, sha in PINS.items():
            need(digest(args.sources / name) == sha, "Independent immutable source differs: " + name)
        request = json.loads((args.sources / "source-request.json").read_bytes())
        need(request["schema"] == "e107-case373-stock-native-v1"
             and request["enabled"] is True and request["session"] == SESSION, "Wrong reviewed request")
        need(request["execution"] == {
            "stock_options_unchanged": True, "stock_stage_timeout_seconds": 60,
            "stock_build_timeout_seconds": 1200, "stock_submission_timeout_seconds": 1800,
            "stock_outer_timeout_seconds": 3600, "native_timeout_seconds": 1800,
            "outer_kill_grace_seconds": 30, "driver_budget_seconds": 18000,
            "strict_compiler_flags": STRICT_FLAGS}, "Execution policy differs")
        with zipfile.ZipFile(args.zip) as archive:
            infos = archive.infolist()
            need(len(infos) == len({i.filename for i in infos}), "Duplicate ZIP member")
            need(len(infos) <= 2500 and sum(i.file_size for i in infos) <= 1024**3, "Unexpected archive size")
            names = {i.filename for i in infos if not i.is_dir()}
            for info in infos:
                p = PurePosixPath(info.filename)
                need(not p.is_absolute() and ".." not in p.parts and "\\" not in info.filename,
                     "Unsafe archive path")
                need(not stat.S_ISLNK(info.external_attr >> 16), "Symlinked ZIP member")
            candidates = [n for n in names if n.endswith("/result/summary.json") or n == "summary.json"]
            need(len(candidates) == 1, "No unique completed driver summary; inspect actual setup logs")
            prefix = candidates[0][:-len("summary.json")]
            fingerprints = {}

            def raw(name):
                need(PurePosixPath(name).is_absolute() is False and ".." not in PurePosixPath(name).parts,
                     "Unsafe requested artifact member")
                info = archive.getinfo(prefix + name)
                need(info.file_size <= 16 * 1024**2, "Unexpectedly large textual member")
                return archive.read(info)

            def read_json(name):
                return json.loads(raw(name))

            def fingerprint(name):
                if name in fingerprints:
                    return fingerprints[name]
                info = archive.getinfo(prefix + name)
                h = hashlib.sha256()
                g = hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
                with archive.open(info) as stream:
                    for block in iter(lambda: stream.read(1024 * 1024), b""):
                        h.update(block)
                        g.update(block)
                value = {"bytes": info.file_size, "sha256": h.hexdigest(), "git_blob": g.hexdigest()}
                fingerprints[name] = value
                return value

            sums = {}
            for line in raw("SHA256SUMS").decode().splitlines():
                match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
                need(match is not None and match[2] not in sums, "Malformed or duplicate checksum row")
                sums[match[2]] = match[1]
            members = {n[len(prefix):] for n in names if n.startswith(prefix)} - {"SHA256SUMS"}
            need(members == set(sums), "Incomplete result checksum inventory")
            for name, sha in sums.items():
                need(fingerprint(name)["sha256"] == sha, "Result checksum differs: " + name)
            report["checksummed_result_files"] = len(sums)
            report["zip_members"] = len(infos)
            summary = read_json("summary.json")
            report["summary_sha256"] = fingerprint("summary.json")["sha256"]
            need(summary["schema"] == "e107-case373-stock-native-receipt-v1"
                 and summary["github_sha"] == summary["driver_checkout_commit"] == HEAD
                 and str(summary["github_run_id"]) == str(RUN)
                 and str(summary["github_run_attempt"]) == str(ATTEMPT), "Driver origin differs")
            need(summary["session"] == SESSION and summary["scope"] == request["scope"], "Scope/credit differs")
            need(summary["publication_performed"] is False and summary["root_problem_proved"] is False
                 and summary["all_990_canonical_leaves_proved"] is False, "Unexpected completion boundary")
            for field, member, local in (
                ("driver_sha256", "provenance/check.py", "source-check.py"),
                ("request_sha256", "provenance/request.json", "source-request.json"),
                ("workflow_sha256", "provenance/e107-packet-case373-82f0.yml", "source-workflow.yml"),
            ):
                need(summary[field] == PINS[local] == fingerprint(member)["sha256"],
                     "Executed control differs from independent committed bytes")
            need(fingerprint("setup/workflow.yml")["sha256"] == PINS["source-workflow.yml"],
                 "Setup workflow provenance differs")

            # Preserve actual raw streams before distinguishing success/failure.
            text_output.mkdir(parents=True, exist_ok=True)
            selected = [n for n in members if n in {"summary.json", "runtime.json"}
                        or n.startswith(("raw/", "stock/", "provenance/", "setup/"))
                        or n.startswith(("runtime-before/", "runtime-after/"))]
            selected.append("SHA256SUMS")
            extracted = []
            for name in sorted(selected):
                data = raw(name)
                dest = text_output / name
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(data)
                extracted.append({"path": name, **fp_bytes(data)})
            inventory = [{"path": n, **fingerprint(n)} for n in sorted(members)]
            inventory_blob = gzip.compress((json.dumps(inventory, sort_keys=True) + "\n").encode(), mtime=0)
            (text_output / "member-identities.json.gz").write_bytes(inventory_blob)
            save(text_output / "text-identities.json", extracted)
            report["retained_text_files"] = len(extracted)
            report["member_inventory_sha256"] = hashlib.sha256(inventory_blob).hexdigest()
            if not (summary["complete"] is True and summary["stock_sequence_accepted"] is True
                    and summary["strict_native_sequence_accepted"] is True):
                completed = summary.get("commands", [])
                report.update(status="Authenticated archive of incomplete verification; no acceptance",
                              driver_failure=summary.get("failure"),
                              first_failed_command=next((c for c in completed
                                                         if c.get("completed") and c.get("exit_code") != 0), None),
                              pending_commands=[c["label"] for c in completed if not c.get("completed")])
                return 2
            need(run["conclusion"] == job["conclusion"] == "success", "Success receipt in unsuccessful run/job")
            for step_name in ("Check the exact Case373 chain with both gates", "Retain actual successes and failures"):
                step = [s for s in job["steps"] if s["name"] == step_name]
                need(len(step) == 1 and step[0]["status"] == "completed"
                     and step[0]["conclusion"] == "success", "Required actual job step failed")
            need(summary["failure"] is None and summary["execution_policy"] == request["execution"],
                 "Failed receipt or changed policy")
            stages = request["stages"]
            need([s["id"] for s in stages] == ["root", "quadrant", "intermediate", "leaf"]
                 and summary["candidate_sources"] == stages, "Candidate inventory differs")
            expected_inputs = request["upstream"]["trusted_files"] + request["canonical"]
            need(len(expected_inputs) == 104 and len(request["canonical"]) == 6, "Wrong trusted closure size")
            need(set(summary["inputs_before"]) == {r["path"] for r in expected_inputs}
                 and summary["inputs_before"] == summary["inputs_after"], "Trusted source invariance failed")
            for row in expected_inputs:
                got = fingerprint("inputs/upstream/" + row["path"])
                need(got == summary["inputs_before"][row["path"]], "Actual input differs from receipt")
                need(got["bytes"] == row["bytes"] and got["git_blob"] == row["git_blob"]
                     and ("sha256" not in row or got["sha256"] == row["sha256"]), "Immutable source pin differs")
            for row in stages:
                need(fingerprint("inputs/candidates/" + row["path"]) == pin_of(row),
                     "Exact candidate source differs")
            runtime = read_json("runtime.json")
            need(runtime == summary["runtime"], "Runtime summary differs")
            for key in ("compiler_sha256", "lake_sha256", "leanchecker_sha256",
                        "lake_manifest_sha256", "mathlib_commit"):
                need(runtime[key] == request["runtime"][key], "Official runtime identity differs")
            need(runtime["formal_commit"] == request["runtime"]["commit"]
                 and "version 4.33.1," in runtime["version"]
                 and request["runtime"]["lean_commit"] in runtime["version"], "Wrong runtime version")
            lock = read_json("runtime-before/lake-manifest.json")
            need(fingerprint("runtime-before/lake-manifest.json")["sha256"] == runtime["lake_manifest_sha256"]
                 and runtime["packages"] == [{"name": p["name"], "rev": p["rev"]} for p in lock["packages"]],
                 "Locked dependency inventory differs")
            need(raw("runtime-before/lean-toolchain").decode().strip() == "leanprover/lean4:v4.33.1"
                 and raw("runtime-before/lean-toolchain") == raw("runtime-after/lean-toolchain")
                 and raw("runtime-before/lake-manifest.json") == raw("runtime-after/lake-manifest.json"),
                 "Runtime toolchain/lock changed")
            before_lake = (args.sources / "formal-lakefile.toml").read_bytes()
            need(raw("runtime-before/lakefile.toml") == before_lake, "Original lakefile differs")
            appended = ('\n[[lean_lib]]\nname = "OMAReductions"\n'
                        'globs = ["OMAReductions.+"]\n'
                        'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
            need(raw("runtime-after/lakefile.toml") == before_lake + appended.encode(),
                 "Stock project configuration differs from unchanged configure_library behavior")
            need(read_json("inputs/upstream/data/catalog.json")["meta"]["upstreamCommit"] == runtime["formal_commit"],
                 "Catalog selects another runtime")

            root_command = summary["stock"]["root"]["command"]
            need(len(root_command["argv"]) == 4 and PurePosixPath(root_command["argv"][3]).is_absolute(),
                 "Wrong stock result location")
            result_root = PurePosixPath(root_command["argv"][3]).parents[2]
            cwd = PurePosixPath(root_command["cwd"])
            formal_root = cwd.parent / "formal"
            need(cwd.is_absolute() and cwd.name == "upstream" and result_root.name == "result",
                 "Wrong isolated execution roots")
            need(summary["stock_environment"] == {
                "OMA_FC": str(formal_root), "OMA_NO_LOCAL_CHECKS": None}, "Unexpected stock environment")
            build = result_root / "native/build"
            sdk = result_root.parent / "lean-4.33.1-linux"
            lean, checker = str(sdk / "bin/lean"), str(sdk / "bin/leanchecker")
            allowed_paths = {str(formal_root / ".lake/build/lib/lean"), str(sdk / "lib/lean")}
            allowed_paths.update(str(formal_root / ".lake/packages" / p["name"] / ".lake/build/lib/lean")
                                 for p in lock["packages"])
            paths = summary["native_search_roots"]
            need(paths[0] == str(build) and paths[-1] == str(sdk / "lib/lean")
                 and str(formal_root / ".lake/build/lib/lean") in paths
                 and all(p in allowed_paths for p in paths[1:]), "Unexpected native import search root")
            commands = summary["commands"]
            need(len(commands) == 14 and len({c["label"] for c in commands}) == 14, "Incomplete command inventory")
            by_label = {c["label"]: c for c in commands}
            resource_rows = []

            def check_command(record, label, argv, directory, seconds):
                need(record == by_label[label] == read_json("raw/" + label + ".json"),
                     "Actual command record differs")
                need(record["label"] == label and record["argv"] == argv and record["cwd"] == str(directory),
                     "Exact executed command/cwd differs")
                need(record["completed"] is True and record["exit_code"] == 0 and record["seconds"] > 0,
                     "Command did not complete with exit zero")
                need(record["timeout_seconds"] == seconds and record["kill_grace_seconds"] == 30,
                     "Command resource policy differs")
                need(record["executed_argv"] == [
                    "/usr/bin/time", "-v", "-o", str(result_root / "raw" / (label + ".resources")),
                    "timeout", "--kill-after=30s", str(seconds) + "s", *argv], "Wrong command wrapper")
                for suffix in ("stdout", "stderr", "resources"):
                    path = "raw/" + label + "." + suffix
                    need(record[suffix] == path and record[suffix + "_sha256"] == fingerprint(path)["sha256"],
                         "Raw command stream/resource identity differs")
                resource = raw(record["resources"]).decode()
                need(re.search(r"(?m)^\s*Exit status: 0\s*$", resource) is not None,
                     "GNU time exit status differs")
                rss = re.findall(r"(?m)^\s*Maximum resident set size \(kbytes\): (\d+)\s*$", resource)
                need(len(rss) == 1, "Missing measured command peak RSS")
                resource_rows.append({"label": label, "seconds": record["seconds"],
                                      "max_rss_kib": int(rss[0]), "scope": "whole wrapped command"})

            def object_set(relative_base):
                primary = relative_base + ".olean"
                actual = {PurePosixPath(n).name: fingerprint(n) for n in members
                          if n.startswith(primary) and PurePosixPath(n).parent == PurePosixPath(primary).parent}
                need(PurePosixPath(primary).name in actual, "Missing primary actual native object")
                with archive.open(prefix + primary) as stream:
                    need(stream.read(5) == b"olean", "Invalid actual native object header")
                return actual

            def stock_module(row, record):
                rel = row["module"].replace(".", "/")
                base = "stock-modules/" + rel
                need(fingerprint(base + ".lean") == record["source"] == pin_of(row),
                     "Genuine staged source differs")
                need(object_set(base) == record["objects"], "Stock native sidecar inventory differs")
                trace_path = base + ".trace"
                need((trace_path in members) == ("lake_trace" in record), "Stock trace inventory differs")
                if "lake_trace" in record:
                    need(fingerprint(trace_path) == record["lake_trace"], "Stock trace bytes differ")

            stock_axioms = {}
            need(set(summary["stock"]) == {"root", "quadrant", "intermediate", "leaf"}, "Incomplete stock stage inventory")
            for index, row in enumerate(stages):
                state = summary["stock"][row["id"]]
                verdict_rel = "stock/" + row["id"] + "/verdict.json"
                command = ["bash", "tools/check.sh", row["path"], str(result_root / verdict_rel)]
                check_command(state["command"], "stock-" + row["id"], command, cwd, 3600)
                need(state["accepted"] is True, "Stock stage was not accepted")
                verdict = read_json(verdict_rel)
                need(verdict == state["verdict"] and fingerprint(verdict_rel)["sha256"] == state["verdict_sha256"],
                     "Original stock verdict bytes differ")
                need(verdict["file"] == row["path"] and verdict["ok"] is True and verdict["errors"] == [],
                     "Wrong source/static stock verdict")
                for key, value in row["expected"].items():
                    need(verdict.get(key) == value, "Stock expected field differs: " + key)
                need(len(verdict.get("hypotheses", [])) == row["hypothesis_count"], "Wrong actual hypotheses")
                log = verdict["log"]
                marker = list(re.finditer(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", log))
                need("OMA guard: ok" in log and len(marker) == 1 and "sorryAx" not in log,
                     "Missing stock guard/nonce or admission present")
                pattern = (r"'" + re.escape(row["expected"]["theorem"]) +
                           r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
                ax = list(re.finditer(pattern, log))
                need(len(ax) == 1 and ax[0].start() > marker[0].end(), "Wrong ordered stock axiom report")
                used = [a.strip() for a in (ax[0].group(1) or "").split(",") if a.strip()]
                need(used == state["axioms"] and set(used) <= ALLOWED, "Disallowed stock axiom")
                stock_axioms[row["id"]] = used
                expected_modules = request["canonical"] + stages[:index]
                need(set(state["modules"]) == {r["module"] for r in expected_modules},
                     "Wrong stock prerequisite closure")
                for dep in expected_modules:
                    stock_module(dep, state["modules"][dep["module"]])

            canonical = request["canonical"]
            canonical_modules = {row["module"] for row in canonical}
            candidate_modules = {row["module"] for row in stages} | {request["audit"]["module"]}
            need(len(canonical) == len(canonical_modules) == 6
                 and canonical_modules.isdisjoint(candidate_modules),
                 "Canonical/candidate native module overlap or wrong ancestor inventory")
            seeded = summary["native_canonical_inputs"]
            need(set(seeded) == canonical_modules, "Wrong seeded canonical object inventory")
            for row in canonical:
                module = row["module"]
                rel = module.replace(".", "/")
                need(NAME.fullmatch(module) is not None and module.startswith("OMAReductions."),
                     "Unsafe seeded canonical module")
                original_objects = object_set("stock-modules/" + rel)
                expected_seed = {"source": pin_of(row),
                                 "stock_path": str(formal_root / ".lake/build/lib/lean" /
                                                   (rel + ".olean")),
                                 "native_path": str(build / (rel + ".olean")),
                                 "objects": original_objects}
                need(seeded[module] == expected_seed,
                     "Seeded source/object provenance differs from genuine stock ancestor")
                need(object_set("native/build/" + rel) == original_objects,
                     "Seeded canonical sidecars are not byte-identical to untouched stock ancestors")

            audit = request["audit"]
            audit_bytes = expected_audit(request)
            native_rows = stages + [{"id": "audit", "module": audit["module"],
                                    "imports": [stages[3]["module"]], **fp_bytes(audit_bytes)}]
            need(len(audit["examples"]) == 4 and len(audit["axiom_names"]) == 8
                 and len(set(audit["axiom_names"])) == 8, "Wrong exact audit contract")
            need(summary["generated_audit"] == {"source": fp_bytes(audit_bytes), "contract": audit},
                 "Generated contract differs")
            need(set(summary["native"]) == {r["module"] for r in native_rows}, "Incomplete native module inventory")
            known = {r["module"]: ("native/build/" + r["module"].replace(".", "/"),
                                   str(build /
                                       (r["module"].replace(".", "/") + ".olean")))
                     for r in request["canonical"]}
            expected_labels = ["stock-root", "stock-quadrant", "stock-intermediate", "stock-leaf"]
            public_reports = None
            for row in native_rows:
                module = row["module"]
                rel = module.replace(".", "/")
                src_rel = rel + ".lean"
                base = "native/build/" + rel
                source = raw(base + ".lean")
                state = summary["native"][module]
                need(state["complete"] is True and fingerprint(base + ".lean") == state["source"] == pin_of(row),
                     "Exact strict native source differs")
                need(re.findall(r"^import ([A-Za-z0-9_.]+)\s*$", source.decode(), re.M) == row["imports"],
                     "Native source import list differs")
                need(set(state["imports"]) == set(row["imports"]), "Native direct import inventory differs")
                for dep in row["imports"]:
                    need(dep in known, "Import is not a genuine earlier module")
                    archived, actual_path = known[dep]
                    need(state["imports"][dep] == {"path": actual_path, "objects": object_set(archived)},
                         "Actual native imported object/sidecars differ")
                compiler_label = "native-" + module + "-compiler"
                kernel_label = "native-" + module + "-kernel"
                expected_labels.extend([compiler_label, kernel_label])
                argv = [lean, *STRICT_FLAGS, "-o", rel + ".olean", src_rel]
                check_command(state["compiler"], compiler_label, argv, build, 1800)
                need(raw("raw/" + compiler_label + ".stderr") == b"", "Native compiler emitted stderr")
                messages = []
                for line in raw("raw/" + compiler_label + ".stdout").decode().splitlines():
                    if line.strip():
                        message = json.loads(line)
                        need(message.get("severity") == "information", "Native warning/error/foreign diagnostic")
                        messages.append(message)
                need(messages == state["diagnostics"], "Actual native diagnostics differ")
                need(object_set(base) == state["objects"], "Native object/sidecar inventory differs")
                check_command(state["kernel"], kernel_label, [checker, "-v", module], build, 1800)
                need(raw("raw/" + kernel_label + ".stderr") == b""
                     and raw("raw/" + kernel_label + ".stdout").decode().strip() == "replaying " + module,
                     "Independent kernel output differs")
                if row["id"] != "audit":
                    need(state["axiom_reports"] == [], "Original source has an unexpected report")
                else:
                    need(source == audit_bytes, "Expected-type audit source changed")
                    positions = {}
                    for number, line in enumerate(source.decode().splitlines(), 1):
                        if line.startswith("#"):
                            positions[number] = line
                    need(len(messages) == 16, "Expected eight actual checks and eight axiom reports")
                    reports, checks_seen = [], []
                    for message in messages:
                        pos = message.get("pos", {})
                        need(PurePosixPath(message.get("fileName", "")).name == audit["module"] + ".lean"
                             and pos.get("column") == 0 and not message.get("caption")
                             and pos.get("line") in positions, "Audit message has the wrong exact source position")
                        directive = positions[pos["line"]]
                        text = message["data"].strip()
                        if directive.startswith("#check "):
                            name = directive.removeprefix("#check ")
                            need(text.startswith(name + " ") or text.startswith(name + "\n")
                                 or text.startswith(name + " :"), "Wrong checked public declaration")
                            checks_seen.append(name)
                        else:
                            name = directive.removeprefix("#print axioms ")
                            match = re.fullmatch(
                                r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                                text)
                            need(match is not None and match[1] == name, "Wrong source-positioned axiom report")
                            used = [a.strip() for a in (match[2] or "").split(",") if a.strip()]
                            need(set(used) <= ALLOWED, "Forbidden recursive public axiom")
                            reports.append({"name": name, "axioms": used, "message": message})
                    need(checks_seen == audit["axiom_names"]
                         and [r["name"] for r in reports] == audit["axiom_names"]
                         and reports == state["axiom_reports"], "Incomplete ordered actual public reports")
                    public_reports = [{"name": r["name"], "axioms": r["axioms"]} for r in reports]
                known[module] = (base, str(build / (rel + ".olean")))
            need([c["label"] for c in commands] == expected_labels, "Actual command order differs")
            report.update(
                complete=True, stock_sequence_accepted=True, strict_native_sequence_accepted=True,
                status="Authenticated genuine canonical root/quadrant/intermediate/case373 acceptance with other range premises explicit",
                stock_stages=4, strict_compiler_passes=5, independent_kernel_passes=5,
                exact_type_checks=4, public_axiom_reports=public_reports,
                stock_axioms=stock_axioms, trusted_files=len(expected_inputs),
                source_sha256={r["id"]: r["sha256"] for r in stages},
                commands=resource_rows,
                evidence_limit="Full outer stock streams retained. Unchanged check.sh retains only the last 6000 inner Lean-log characters. No local Lean execution is performed by this auditor.")
        return 0
    except Exception as error:
        report.update(failure=str(error), status="Complete acceptance not authenticated")
        return 1
    finally:
        report["checks"] = checks
        save(report_path, report)
        print(json.dumps({k: report[k] for k in ("status", "complete", "external_artifact_authenticated",
                                                "failure", "checks")}, sort_keys=True))


if __name__ == "__main__":
    raise SystemExit(main())
