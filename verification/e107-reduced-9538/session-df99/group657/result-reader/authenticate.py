"""Authenticate OUR actual E107 Group657 hosted artifact, without rerunning Lean.

Require independent final GitHub run/job/artifact metadata and the immutable
reviewed harness sources. Stream ZIP hashes and retain only compact text.
Actions success, source text, or a standalone printed theorem is insufficient.
"""
import argparse
from datetime import datetime, timezone
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import zipfile


# Run identifiers are mandatory explicit inputs, bound to direct final API metadata.
SESSION = "sess-20261214-0410-df99"
BRANCH = "swarm/problem-Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
PINS = {'source-check.py': '94bb2ca5e5908a71d47a060a5507ca7fe396b8c9f5887f9758adc7a8e7263deb', 'formal-lakefile.toml': '738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c', 'source-workflow.yml': '5c1c1062832ee9930f2118441f19bf6ceaadde3412ce5ce64e1d05f19e3d47fe', 'source-request.json': 'b6e508158352b014bf8a05d57ea1a74fad7affbb6c97cac3c926f3cd5c865f38', 'source-lint-report.json': 'ab18de47c7106aa3671ab0452105310d8f9add995700a0e1c49f6de38e48f29e'}
INVENTORY = {'stock_ids': ['root', 'quadrant', 'intermediate', 'leaf23', 'leaf24', 'leaf25', 'leaf26'], 'stock_count': 7, 'leaf_ids': ['leaf23', 'leaf24', 'leaf25', 'leaf26'], 'leaf_count': 4, 'hypothesis_counts': [4, 3, 4, 0, 0, 0, 0], 'validation_ids': ['wrapper23', 'wrapper24', 'wrapper25', 'wrapper26', 'close_group'], 'validation_count': 5, 'source_count': 12, 'audit_ids': ['leaf23', 'leaf24', 'leaf25', 'leaf26', 'combined'], 'native_count': 17, 'type_count': 21, 'axiom_count': 37, 'seed_stock_stage': 'leaf26', 'exact_target': 'OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H3_R2.H2', 'group_range': [657, 716], 'command_count': 41, 'raw_stream_count': 123, 'audit_message_count': 74}
RUN_BINDING = {'enabled': True, 'activation_commit': 'aa9e66dfae21b9dabf6a29ac703c0dd899a1630a', 'run_id': 49222780031, 'attempt': 1, 'workflow_id': 453053233, 'job_id': 151428024870}
STRICT_FLAGS = ["--root=.", "-j1", "-M24000", "-DElab.async=false",
                "-DwarningAsError=true", "-DautoImplicit=false",
                "-DrelaxedAutoImplicit=false", "--json"]
checks = 0
check_log = []


def need(condition, message):
    global checks
    checks += 1
    check_log.append({"check": message, "passed": bool(condition)})
    if not condition:
        raise ValueError(message)


def strict_json(data):
    def pairs(items):
        result = {}
        for key, value in items:
            if key in result:
                raise ValueError("Duplicate JSON field: " + str(key))
            result[key] = value
        return result
    def bad_constant(value):
        raise ValueError("Nonfinite JSON value: " + value)
    return json.loads(data, object_pairs_hook=pairs, parse_constant=bad_constant)


def git_bytes(repository, *arguments):
    return subprocess.check_output(["git", "-C", str(repository), *arguments],
                                   env=dict(os.environ, GIT_NO_LAZY_FETCH="1"))


def safe_name(name, directory=False):
    need(isinstance(name, str) and name and len(name) <= 4096, "Invalid archive/member path length")
    value = name[:-1] if directory and name.endswith("/") else name
    path = PurePosixPath(value)
    need(not path.is_absolute() and path.as_posix() == value
         and all(part not in ("", ".", "..") for part in value.split("/"))
         and "\\" not in value and ":" not in value
         and not any(ord(c) < 32 or ord(c) == 127 for c in value),
         "Unsafe or noncanonical archive/member path: " + repr(name))
    return value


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


def expected_audit(audit):
    lines = ["import " + name for name in audit["imports"]]
    lines.extend(["", "/-! Exact Group657 " + audit["id"] + " public type and axiom contracts. -/", ""])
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
    cli.add_argument("--sources", type=Path, default=Path(__file__).resolve().parent / "frozen-gate")
    cli.add_argument("--repository", type=Path, required=True,
                     help="Read-only local math-work Git repository containing the actual activation commit")
    cli.add_argument("--activation-commit", required=True)
    cli.add_argument("--run-id", type=int, required=True)
    cli.add_argument("--attempt", type=int, required=True)
    cli.add_argument("--workflow-id", type=int, required=True)
    cli.add_argument("--job-id", type=int, required=True)
    cli.add_argument("--artifact-id", type=int, required=True)
    cli.add_argument("--report", type=Path)
    cli.add_argument("--text-output", type=Path)
    args = cli.parse_args()
    RUN, ATTEMPT, HEAD = args.run_id, args.attempt, args.activation_commit
    WORKFLOW, JOB, ARTIFACT = args.workflow_id, args.job_id, args.artifact_id
    report_path = args.report or args.metadata / "independent-audit.json"
    text_output = args.text_output or args.metadata / "authenticated-text"
    report = {
        "schema": "e107-group657-independent-artifact-audit-v1",
        "observed_utc": datetime.now(timezone.utc).isoformat(),
        "auditor_sha256": digest(Path(__file__).resolve()),
        "run_id": RUN, "attempt": ATTEMPT, "head_sha": HEAD, "job_id": JOB,
        "external_artifact_authenticated": False, "complete": False,
        "stock_sequence_accepted": False, "strict_native_sequence_accepted": False,
        "new_lean_execution": False, "root_problem_proved": False, "group657_closed": False,
        "all_990_canonical_leaves_proved": False, "publication_performed": False,
        "failure": None,
    }
    try:
        need(RUN_BINDING["enabled"] is True and
             (HEAD, RUN, ATTEMPT, WORKFLOW, JOB) ==
             (RUN_BINDING["activation_commit"], RUN_BINDING["run_id"], RUN_BINDING["attempt"],
              RUN_BINDING["workflow_id"], RUN_BINDING["job_id"]),
             "Reader run binding is disabled or actual run identifiers differ")
        report["independent_run_binding"] = RUN_BINDING
        need(re.fullmatch(r"[0-9a-f]{40}", HEAD) is not None
             and all(type(i) is int and i > 0 for i in (RUN, ATTEMPT, WORKFLOW, JOB, ARTIFACT)),
             "Missing or invalid immutable run binding")
        need(args.zip.is_file() and not args.zip.is_symlink(), "ZIP is not a regular independent artifact file")
        metadata = {}
        for name in ("run-final.json", "jobs-final.json", "artifact.json"):
            metadata[name] = strict_json((args.metadata / name).read_bytes())
        report["metadata_sha256"] = {n: digest(args.metadata / n) for n in metadata}
        run, jobs, artifact = (metadata[n] for n in ("run-final.json", "jobs-final.json", "artifact.json"))
        need(run["id"] == RUN and run["run_attempt"] == ATTEMPT and run["head_sha"] == HEAD,
             "Actual run/attempt/head differs")
        need(run["workflow_id"] == WORKFLOW and run["event"] == "push"
             and run["repository"]["full_name"] == "tharunekam/math-work"
             and run["head_repository"]["full_name"] == "tharunekam/math-work"
             and run["head_branch"] == BRANCH
             and run["path"] == ".github/workflows/e107-packet-group657-df99.yml"
             and run["name"] == "E107 Group657 exact sibling and closure verification df99",
             "Wrong source workflow/branch")
        need(run["url"] == f"https://api.github.com/repos/tharunekam/math-work/actions/runs/{RUN}"
             and run["html_url"] == f"https://github.com/tharunekam/math-work/actions/runs/{RUN}",
             "Run metadata is from an unexpected repository endpoint")
        need(run["status"] == "completed", "Actual run is not complete")
        matches = [j for j in jobs["jobs"] if j["id"] == JOB and j["name"] == "group657-stock-and-native"]
        need(len(matches) == 1 and jobs["total_count"] == len(jobs["jobs"]) == 1, "Wrong or incomplete job inventory")
        job = matches[0]
        need(job["run_id"] == RUN and job["status"] == "completed", "Actual job is not complete")
        for field, value in (("head_sha", HEAD), ("run_attempt", ATTEMPT),
                             ("head_branch", BRANCH), ("workflow_name", run["name"])):
            need(job[field] == value, "Actual job origin differs: " + field)
        need(job["labels"] == ["ubuntu-24.04"]
             and job["run_url"] == run["url"], "Actual job runner or run endpoint differs")
        need(artifact["id"] == ARTIFACT and artifact["name"] == f"e107-packet-group657-df99-{RUN}-{ATTEMPT}"
             and artifact["expired"] is False, "Wrong or expired artifact")
        origin = artifact["workflow_run"]
        need(origin["id"] == RUN and origin["head_sha"] == HEAD and origin["head_branch"] == BRANCH
             and origin["repository_id"] == run["repository"]["id"]
             and origin["head_repository_id"] == run["head_repository"]["id"],
             "Artifact origin differs")
        need(artifact["url"] == f"https://api.github.com/repos/tharunekam/math-work/actions/artifacts/{ARTIFACT}"
             and artifact["archive_download_url"] == artifact["url"] + "/zip", "Artifact endpoint differs")
        zip_sha = digest(args.zip)
        need(artifact["digest"] == "sha256:" + zip_sha
             and artifact["size_in_bytes"] == args.zip.stat().st_size, "ZIP/API digest or size mismatch")
        report.update(external_artifact_authenticated=True, artifact_id=artifact["id"],
                      artifact_sha256=zip_sha, artifact_bytes=args.zip.stat().st_size,
                      run_conclusion=run["conclusion"], job_conclusion=job["conclusion"])
        for name, sha in PINS.items():
            need(digest(args.sources / name) == sha, "Independent immutable source differs: " + name)
        request = strict_json((args.sources / "source-request.json").read_bytes())
        source_lint = strict_json((args.sources / "source-lint-report.json").read_bytes())
        need(source_lint["status"] == "STATIC_TRANSFORMATION_AND_CURRENT_LINT_PASS_NATIVE_GATE_PENDING"
             and source_lint["failed_checks"] == 0, "Independent source lint evidence not passed")
        lint_by_stage = {row["stage"]: row["verdict"] for row in source_lint["linter_runs"]}
        gate_path = "verification/e107-reduced-9538/session-df99/group657/gate"
        controls = {"source-check.py": gate_path + "/check.py", "source-request.json": gate_path + "/request.json",
                    "source-workflow.yml": request["workflow_path"]}
        for local, committed in controls.items():
            need(git_bytes(args.repository, "show", HEAD + ":" + committed) == (args.sources / local).read_bytes(),
                 "Actual activation commit differs from frozen control: " + committed)
        for row in request["stages"] + request["validation_sources"]:
            need(fp_bytes(git_bytes(args.repository, "show", HEAD + ":" + row["source_path"])) == pin_of(row),
                 "Actual activation commit differs from pinned source: " + row["id"])
        need(request["schema"] == "e107-group657-stock-native-v1"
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
            normalized = set()
            for info in infos:
                need(info.orig_filename == info.filename,
                     "ZIP parser normalized or truncated an original member name")
                normal = safe_name(info.filename, directory=info.is_dir())
                need(normal not in normalized, "Duplicate normalized ZIP member")
                normalized.add(normal)
                mode = stat.S_IFMT(info.external_attr >> 16)
                need(mode in ((0, stat.S_IFDIR) if info.is_dir() else (0, stat.S_IFREG)),
                     "Symlinked or special ZIP member")
                need(not info.is_dir() or info.file_size == 0, "Directory member contains unaccounted data")
                need(not (info.flag_bits & 1), "Encrypted ZIP member")
            full_fingerprints = {}

            def full_fingerprint(name):
                safe_name(name)
                if name in full_fingerprints:
                    return full_fingerprints[name]
                info = archive.getinfo(name)
                need(not info.is_dir(), "File identity requested for directory")
                h = hashlib.sha256()
                g = hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
                count = 0
                with archive.open(info) as stream:
                    for block in iter(lambda: stream.read(1024 * 1024), b""):
                        count += len(block)
                        h.update(block)
                        g.update(block)
                need(count == info.file_size, "Uncompressed ZIP member size differs")
                value = {"bytes": count, "sha256": h.hexdigest(), "git_blob": g.hexdigest()}
                full_fingerprints[name] = value
                return value

            # Every ZIP file is read (therefore CRC-checked) and authenticated,
            # including files outside the driver's result directory.
            full_inventory = [{"path": name, **full_fingerprint(name)} for name in sorted(names)]
            full_blob = gzip.compress((json.dumps(full_inventory, sort_keys=True) + "\n").encode(), mtime=0)
            entry_inventory = [{"path": info.filename, "directory": info.is_dir(),
                                "uncompressed_bytes": info.file_size, "compressed_bytes": info.compress_size,
                                "compression_method": info.compress_type, "crc32": f"{info.CRC:08x}",
                                "flags": info.flag_bits, "unix_mode": oct(info.external_attr >> 16),
                                "header_offset": info.header_offset}
                               for info in sorted(infos, key=lambda item: item.filename)]
            entry_blob = gzip.compress((json.dumps(entry_inventory, sort_keys=True) + "\n").encode(), mtime=0)
            text_output.mkdir(parents=True, exist_ok=True)
            (text_output / "full-zip-member-identities.json.gz").write_bytes(full_blob)
            (text_output / "zip-entry-inventory.json.gz").write_bytes(entry_blob)
            report.update(zip_members=len(infos), zip_files=len(names),
                          full_zip_inventory_sha256=hashlib.sha256(full_blob).hexdigest(),
                          zip_entry_inventory_sha256=hashlib.sha256(entry_blob).hexdigest(),
                          full_zip_inventory_authenticated=True,
                          actual_failed_steps=[{"name": s["name"], "status": s["status"], "conclusion": s["conclusion"]}
                                               for s in job["steps"] if s["conclusion"] not in ("success", "skipped")])
            candidates = [n for n in names if n == "summary.json" or
                          (PurePosixPath(n).name == "summary.json" and PurePosixPath(n).parent.name == "result")]
            if len(candidates) != 1:
                report.update(status="Authenticated ZIP without a unique driver summary; no acceptance",
                              missing_driver_receipt=True)
                setup_names = [n for n in names if "/result/setup/" in n
                               or n.startswith(("result/setup/", "setup/"))]
                for index, name in enumerate(sorted(setup_names)):
                    info = archive.getinfo(name)
                    if info.file_size <= 16 * 1024**2:
                        (text_output / ("setup-diagnostic-" + str(index) + "-" + PurePosixPath(name).name)).write_bytes(archive.read(info))
                need(digest(args.zip) == zip_sha, "ZIP changed while authenticating partial result")
                return 2
            prefix = candidates[0][:-len("summary.json")]

            # The second uploaded path is the exact committed gate directory.
            # Infer only its ZIP packaging prefix, then compare every file to Git.
            outside = {name for name in names if not name.startswith(prefix)}
            gate_requests = [n for n in outside if n.endswith("/gate/request.json") or n == "request.json"]
            need(len(gate_requests) == 1, "No unique independently uploaded gate directory")
            gate_prefix = gate_requests[0][:-len("request.json")]
            tree = git_bytes(args.repository, "ls-tree", "-rz", HEAD, "--", gate_path)
            expected_gate = {}
            for record in tree.split(b"\0"):
                if not record:
                    continue
                header, path = record.split(b"\t", 1)
                mode, kind, blob = header.decode().split()
                path = path.decode()
                need(kind == "blob" and mode in ("100644", "100755") and path.startswith(gate_path + "/"),
                     "Unexpected committed gate tree entry")
                relative = path[len(gate_path) + 1:]
                safe_name(relative)
                # actions/upload-artifact's reviewed default excludes hidden files.
                if any(part.startswith(".") for part in PurePosixPath(relative).parts):
                    continue
                expected_gate[gate_prefix + relative] = (path, blob)
            need(outside == set(expected_gate), "Full uploaded gate member inventory differs from activation commit")
            for member, (path, blob) in expected_gate.items():
                actual = full_fingerprint(member)
                committed = git_bytes(args.repository, "show", HEAD + ":" + path)
                need(actual == fp_bytes(committed) and actual["git_blob"] == blob,
                     "Uploaded gate member differs from actual activation commit: " + path)
            report["uploaded_gate_files_authenticated"] = len(expected_gate)
            report["result_zip_prefix"] = prefix
            report["uploaded_gate_zip_prefix"] = gate_prefix

            def raw(name):
                safe_name(name)
                info = archive.getinfo(prefix + name)
                need(info.file_size <= 16 * 1024**2, "Unexpectedly large textual member")
                return archive.read(info)

            def read_json(name):
                return strict_json(raw(name))

            def fingerprint(name):
                safe_name(name)
                return full_fingerprint(prefix + name)

            sums = {}
            for line in raw("SHA256SUMS").decode().splitlines():
                match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
                need(match is not None and match[2] not in sums, "Malformed or duplicate checksum row")
                safe_name(match[2])
                sums[match[2]] = match[1]
            members = {n[len(prefix):] for n in names if n.startswith(prefix)} - {"SHA256SUMS"}
            need(members == set(sums), "Incomplete result checksum inventory")
            for name, sha in sums.items():
                need(fingerprint(name)["sha256"] == sha, "Result checksum differs: " + name)
            report["checksummed_result_files"] = len(sums)
            report["all_result_checksums_authenticated"] = True
            summary = read_json("summary.json")
            report["summary_sha256"] = fingerprint("summary.json")["sha256"]
            need(summary["schema"] == "e107-group657-stock-native-receipt-v1"
                 and summary["github_sha"] == summary["driver_checkout_commit"] == HEAD
                 and str(summary["github_run_id"]) == str(RUN)
                 and str(summary["github_run_attempt"]) == str(ATTEMPT), "Driver origin differs")
            need(summary["session"] == SESSION and summary["scope"] == request["scope"], "Scope/credit differs")
            need(summary["publication_performed"] is False and summary["root_problem_proved"] is False
                 and summary["all_990_canonical_leaves_proved"] is False, "Unexpected completion boundary")
            for field, member, local in (
                ("driver_sha256", "provenance/check.py", "source-check.py"),
                ("request_sha256", "provenance/request.json", "source-request.json"),
                ("workflow_sha256", "provenance/e107-packet-group657-df99.yml", "source-workflow.yml"),
            ):
                need(summary[field] == PINS[local] == fingerprint(member)["sha256"],
                     "Executed control differs from independent committed bytes")
            need(fingerprint("setup/workflow.yml")["sha256"] == PINS["source-workflow.yml"],
                 "Setup workflow provenance differs")

            # Preserve actual raw streams before distinguishing success/failure.
            text_output.mkdir(parents=True, exist_ok=True)
            selected = [n for n in members if n in {"summary.json", "runtime.json"}
                        or n.startswith(("raw/", "stock/", "provenance/", "setup/"))
                        or n.startswith(("runtime-before/", "runtime-after/"))
                        or n in {"native/build/" + a["module"] + ".lean" for a in request["audits"]}]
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
                need(digest(args.zip) == zip_sha, "ZIP changed while authenticating incomplete verification")
                return 2
            need(run["conclusion"] == job["conclusion"] == "success", "Success receipt in unsuccessful run/job")
            for step_name in ("Check Group657 originals and exact namespace closure", "Retain actual successes and failures"):
                step = [s for s in job["steps"] if s["name"] == step_name]
                need(len(step) == 1 and step[0]["status"] == "completed"
                     and step[0]["conclusion"] == "success", "Required actual job step failed")
            need(summary["failure"] is None and summary["execution_policy"] == request["execution"],
                 "Failed receipt or changed policy")
            stages = request["stages"]
            validation_sources = request["validation_sources"]
            audits = request["audits"]
            all_sources = stages + validation_sources
            need([s["id"] for s in stages] == INVENTORY["stock_ids"]
                 and summary["candidate_sources"] == stages, "Candidate inventory differs")
            need([s["expected"]["type"] for s in stages] == ["reduction"] * 3 + ["step"] * INVENTORY["leaf_count"]
                 and [s["hypothesis_count"] for s in stages] == INVENTORY["hypothesis_counts"], "Original stock kinds or premises differ")
            need([s["id"] for s in validation_sources] == INVENTORY["validation_ids"]
                 and summary["validation_sources"] == validation_sources, "Native-only source inventory differs")
            need(request["native_seed_stock_stage"] == INVENTORY["seed_stock_stage"] and request["proof_source_cap_bytes"] == 524288,
                 "Canonical seed anchor or source cap differs")
            need(summary["group657_closed"] is True, "Complete receipt does not close the exact group")
            need(stages[0]["imports"] == [request["canonical"][-1]["module"]]
                 and stages[1]["imports"] == [stages[0]["module"]]
                 and stages[2]["imports"] == [stages[1]["module"]]
                 and all(s["imports"] == [stages[2]["module"]] for s in stages[3:]),
                 "Original sibling import graph differs from the independent exact contract")
            need(all(s["imports"] == [stages[2]["module"]] for s in validation_sources[:-1])
                 and validation_sources[-1]["imports"] == [s["module"] for s in validation_sources[:-1]],
                 "Namespace wrapper or closure imports an original sibling")
            need([s["target"] for s in validation_sources[:-1]] == [s["expected"]["target"] for s in stages[3:]]
                 and validation_sources[-1]["target"] == stages[2]["expected"]["target"]
                 and validation_sources[-1]["hypothesis_count"] == 0,
                 "Wrapper targets or unconditional group conclusion differ")
            need([a["id"] for a in audits] == INVENTORY["audit_ids"]
                 and [a["imports"] for a in audits] == [[s["module"]] for s in stages[3:]]
                 + [[validation_sources[-1]["module"]]], "Original and combined audits are not isolated")
            need(len({s["id"] for s in all_sources}) == len(all_sources) == INVENTORY["source_count"]
                 and len({s["module"] for s in all_sources}) == INVENTORY["source_count"], "Duplicate exact source identity")
            expected_inputs = request["upstream"]["trusted_files"] + request["canonical"]
            need(len(expected_inputs) == len({r["path"] for r in expected_inputs}) == 109
                 and len(request["upstream"]["trusted_files"]) == 103
                 and len(request["canonical"]) == 6, "Wrong trusted closure size")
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
            for row in validation_sources:
                rel = row["module"].replace(".", "/") + ".lean"
                need(fingerprint("inputs/validation/" + rel) == pin_of(row),
                     "Exact validation-only source differs")
            need(all(row["bytes"] <= 524288 for row in all_sources), "Source cap exceeded")
            runtime = read_json("runtime.json")
            need(runtime == summary["runtime"], "Runtime summary differs")
            for key in ("compiler_sha256", "lake_sha256", "leanchecker_sha256",
                        "lake_manifest_sha256", "mathlib_commit"):
                need(runtime[key] == request["runtime"][key], "Official runtime identity differs")
            need(runtime["formal_commit"] == request["runtime"]["commit"]
                 and "version 4.33.1," in runtime["version"]
                 and request["runtime"]["lean_commit"] in runtime["version"], "Wrong runtime version")
            need(raw("setup/lean-version.txt").decode().strip() == runtime["version"],
                 "Actual setup compiler version differs from runtime receipt")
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
            need(len(commands) == INVENTORY["command_count"] and len({c["label"] for c in commands}) == INVENTORY["command_count"], "Incomplete command inventory")
            by_label = {c["label"]: c for c in commands}
            need({n for n in members if n.startswith("raw/")} ==
                 {"raw/" + c["label"] + "." + suffix for c in commands
                  for suffix in ("json", "stdout", "stderr", "resources")},
                 "Full raw inventory is not exactly 41 receipts and 123 streams/resources")
            resource_rows = []
            command_utc = []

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
                need(re.findall(r"(?m)^\s*Exit status: (\d+)\s*$", resource) == ["0"],
                     "GNU time exit status differs")
                need(re.findall(r'(?m)^\s*Command being timed: "(.*)"\s*$', resource)
                     == [" ".join(record["executed_argv"][4:])], "GNU time measured command differs")
                rss = re.findall(r"(?m)^\s*Maximum resident set size \(kbytes\): (\d+)\s*$", resource)
                need(len(rss) == 1 and int(rss[0]) > 0, "Missing measured command peak RSS")
                walls = re.findall(r"(?m)^\s*Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): ([\d:.]+)\s*$", resource)
                need(len(walls) == 1, "Missing measured command wall time")
                wall = 0.0
                for component in walls[0].split(":"):
                    wall = wall * 60 + float(component)
                need(abs(wall - record["seconds"]) <= 2.0, "Command receipt and GNU time duration disagree")
                stamp = datetime.fromisoformat(record["utc"].replace("Z", "+00:00"))
                start = datetime.fromisoformat(job["started_at"].replace("Z", "+00:00"))
                finish = datetime.fromisoformat(job["completed_at"].replace("Z", "+00:00"))
                need(stamp.tzinfo is not None and start <= stamp <= finish, "Command timestamp lies outside actual job")
                command_utc.append(stamp)
                resource_rows.append({"label": label, "seconds": record["seconds"],
                                      "measured_wall_seconds": wall,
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
            need(set(summary["stock"]) == set(INVENTORY["stock_ids"]), "Incomplete stock stage inventory")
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
                lint_contract = lint_by_stage[row["id"]]
                need(all(key in verdict and verdict[key] == value for key, value in lint_contract.items()),
                     "Actual stock theorem/import/target/hypothesis bodies differ from executed independent lint")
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
                # The independently pinned graph has exactly three common reductions.
                # Earlier sibling proofs are never ancestors of a later sibling.
                expected_modules = request["canonical"] + stages[:min(index, 3)]
                need(set(state["modules"]) == {r["module"] for r in expected_modules},
                     "Wrong stock prerequisite closure")
                need(state["ancestor_modules"] == [r["module"] for r in expected_modules],
                     "Recorded ancestor order differs from the independent exact closure")
                for dep in expected_modules:
                    stock_module(dep, state["modules"][dep["module"]])

            canonical = request["canonical"]
            canonical_modules = {row["module"] for row in canonical}
            candidate_modules = {row["module"] for row in all_sources} | {audit["module"] for audit in audits}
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
                anchor = summary["stock"][INVENTORY["seed_stock_stage"]]["modules"][module]
                need(anchor["source"] == pin_of(row) and anchor["objects"] == original_objects,
                     "Canonical seed is not bound to the last original stock leaf")
                expected_seed = {"source": pin_of(row),
                                 "stock_path": str(formal_root / ".lake/build/lib/lean" /
                                                   (rel + ".olean")),
                                 "native_path": str(build / (rel + ".olean")),
                                 "objects": original_objects}
                need(seeded[module] == expected_seed,
                     "Seeded source/object provenance differs from genuine stock ancestor")
                need(object_set("native/build/" + rel) == original_objects,
                     "Seeded canonical sidecars are not byte-identical to untouched stock ancestors")

            native_rows = list(all_sources)
            audit_by_module, audit_bytes_by_module = {}, {}
            generated_audits = {}
            for index, audit in enumerate(audits):
                audit_bytes = expected_audit(audit)
                expected_names = 8 if index < INVENTORY["leaf_count"] else INVENTORY["validation_count"]
                expected_examples = 4 if index < INVENTORY["leaf_count"] else INVENTORY["validation_count"]
                need(len(audit["examples"]) == expected_examples and len(audit["axiom_names"]) == expected_names
                     and len(set(audit["axiom_names"])) == expected_names, "Wrong exact audit contract")
                need(audit["module"] not in audit_by_module and NAME.fullmatch(audit["module"])
                     and all(NAME.fullmatch(name) for name in audit["axiom_names"]), "Invalid or duplicate audit identity")
                audit_by_module[audit["module"]] = audit
                audit_bytes_by_module[audit["module"]] = audit_bytes
                generated_audits[audit["id"]] = {"source": fp_bytes(audit_bytes), "contract": audit}
                native_rows.append({"id": "audit-" + audit["id"], "module": audit["module"],
                                    "imports": audit["imports"], **fp_bytes(audit_bytes)})
            need(summary["generated_audits"] == generated_audits, "Generated contracts differ")
            need(len(native_rows) == len({r["module"] for r in native_rows}) == INVENTORY["native_count"]
                 and set(summary["native"]) == {r["module"] for r in native_rows}, "Incomplete native module inventory")
            need(sum(len(audit["examples"]) for audit in audits) == INVENTORY["type_count"]
                 and sum(len(audit["axiom_names"]) for audit in audits) == INVENTORY["axiom_count"], "Complete type/axiom inventory differs")
            known = {r["module"]: ("native/build/" + r["module"].replace(".", "/"),
                                   str(build /
                                       (r["module"].replace(".", "/") + ".olean")))
                     for r in request["canonical"]}
            expected_labels = ["stock-" + row["id"] for row in stages]
            public_reports, reports_by_audit = [], {}
            audit_message_count = 0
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
                        message = strict_json(line)
                        need(message.get("severity") == "information", "Native warning/error/foreign diagnostic")
                        messages.append(message)
                need(messages == state["diagnostics"], "Actual native diagnostics differ")
                need(object_set(base) == state["objects"], "Native object/sidecar inventory differs")
                check_command(state["kernel"], kernel_label, [checker, "-v", module], build, 1800)
                need(raw("raw/" + kernel_label + ".stderr") == b""
                     and raw("raw/" + kernel_label + ".stdout").decode().strip() == "replaying " + module,
                     "Independent kernel output differs")
                if module not in audit_by_module:
                    need(state["axiom_reports"] == [], "Original source has an unexpected report")
                    need(not any(re.search(r"depends? on (?:any )?axioms", str(m.get("data", ""))) for m in messages),
                         "Original native source emits an unexpected unrecorded axiom report")
                else:
                    audit = audit_by_module[module]
                    audit_bytes = audit_bytes_by_module[module]
                    need(source == audit_bytes, "Expected-type audit source changed")
                    positions = {}
                    for number, line in enumerate(source.decode().splitlines(), 1):
                        if line.startswith("#"):
                            positions[number] = line
                    need(len(messages) == 2 * len(audit["axiom_names"]), "Expected exact checks and axiom reports for this audit")
                    audit_message_count += len(messages)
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
                    reports_by_audit[audit["id"]] = [{"name": r["name"], "axioms": r["axioms"]} for r in reports]
                    public_reports.extend({"audit_id": audit["id"], "audit_module": module,
                                           "name": r["name"], "axioms": r["axioms"]} for r in reports)
                known[module] = (base, str(build / (rel + ".olean")))
            need([c["label"] for c in commands] == expected_labels, "Actual command order differs")
            need(command_utc == sorted(command_utc), "Recorded command timestamps are not ordered")
            need(audit_message_count == INVENTORY["audit_message_count"] and len(public_reports) == INVENTORY["axiom_count"]
                 and list(reports_by_audit) == INVENTORY["audit_ids"],
                 "Incomplete ordered isolated/combined public audit coverage")
            report.update(
                complete=True, stock_sequence_accepted=True, strict_native_sequence_accepted=True,
                status="Authenticated seven genuine stock stages and independent namespace-wrapper composition of exact third-quadrant.H2 for cases657 through715; other quadrant and root premises remain explicit",
                group657_closed=True, stock_stages=INVENTORY["stock_count"], strict_compiler_passes=INVENTORY["native_count"], independent_kernel_passes=INVENTORY["native_count"],
                exact_type_checks=INVENTORY["type_count"], public_axiom_reports=public_reports,
                public_axiom_reports_by_audit=reports_by_audit, source_positioned_audit_messages=audit_message_count,
                stock_ancestor_modules={row["id"]: summary["stock"][row["id"]]["ancestor_modules"] for row in stages},
                stock_axioms=stock_axioms, trusted_files=len(expected_inputs),
                source_sha256={r["id"]: r["sha256"] for r in all_sources},
                commands=resource_rows,
                raw_command_receipts=INVENTORY["command_count"], raw_streams_and_resources=INVENTORY["raw_stream_count"],
                evidence_limit="Full outer stock streams retained. Unchanged check.sh retains only the last 6000 inner Lean-log characters. No local Lean execution is performed by this auditor.")
            need(digest(args.zip) == zip_sha, "ZIP changed during full artifact authentication")
        return 0
    except Exception as error:
        report.update(failure=str(error), status="Complete acceptance not authenticated")
        return 1
    finally:
        report["checks"] = checks
        report["failed_checks"] = sum(not row["passed"] for row in check_log)
        report["finished_utc"] = datetime.now(timezone.utc).isoformat()
        if report["failure"] is not None:
            report.update(complete=False, stock_sequence_accepted=False,
                          strict_native_sequence_accepted=False, group657_closed=False)
        if text_output.exists():
            check_blob = gzip.compress((json.dumps(check_log, sort_keys=True) + "\n").encode(), mtime=0)
            (text_output / "authentication-checks.json.gz").write_bytes(check_blob)
            report["checks_log_sha256"] = hashlib.sha256(check_blob).hexdigest()
        save(report_path, report)
        print(json.dumps({k: report[k] for k in ("status", "complete", "external_artifact_authenticated",
                                                "failure", "checks")}, sort_keys=True))


if __name__ == "__main__":
    raise SystemExit(main())
