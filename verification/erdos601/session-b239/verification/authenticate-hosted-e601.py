#!/usr/bin/env python3
"""Authenticate one exact E601 hosted receipt; never execute downloaded Lean/code.

The expected file is prepared independently from native Git objects before the
run. Its completed-run metadata fingerprints must later be bound to official
GitHub API observations. Pending bindings always prevent acceptance.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import zipfile


class Rejected(Exception):
    pass


class Pending(Exception):
    pass


def require(condition, message):
    if not condition:
        raise Rejected(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_hash(kind, data):
    header = kind.encode() + b" " + str(len(data)).encode() + b"\0"
    return hashlib.sha1(header + data).hexdigest()


def canonical_json_hash(obj):
    return sha256(json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode())


def unique_object(pairs):
    out = {}
    for key, value in pairs:
        require(key not in out, "duplicate JSON key: " + key)
        out[key] = value
    return out


def json_object(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object)


def source_code(text):
    """Match the original checker's nested-comment treatment without executing it."""
    result, i, depth = [], 0, 0
    while i < len(text):
        if depth == 0 and text[i] == "«":
            end = text.find("»", i + 1)
            require(end >= 0, "unterminated quoted Lean identifier")
            result.append(text[i:end + 1]); i = end + 1
        elif depth == 0 and text[i] == '"':
            end = i + 1
            while end < len(text) and text[end] != '"':
                end += 2 if text[end] == "\\" else 1
            require(end < len(text), "unterminated Lean string")
            result.append(text[i:end + 1]); i = end + 1
        elif depth == 0 and text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text.startswith("/-", i):
            result.append(" "); depth += 1; i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1; i += 2
        else:
            if depth == 0 or text[i] == "\n":
                result.append(text[i])
            i += 1
    require(depth == 0, "unterminated Lean block comment")
    return "".join(result)


IMPORTS = re.compile(r"^(?:public\s+)?import\s+(\S+)", re.M)
AUDITS = re.compile(r"^#print axioms ([\w.]+)\s*$", re.M)
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b")
AUDIT_REPORT = re.compile(
    r"^'([\w.]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$", re.M)
DIAGNOSTIC = re.compile(r"(?:^|:\s)(?:error|warning)(?:\([^\n)]*\))?:", re.M)
HEX64 = re.compile(r"[0-9a-f]{64}\Z")


def parsed_manifest(raw):
    values = {}
    for line in raw.decode("utf-8").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z][A-Za-z0-9_]*\.lean)", line)
        require(match is not None, "malformed source manifest line")
        digest, filename = match.groups()
        require(filename not in values, "duplicate source manifest entry: " + filename)
        values[filename] = digest
    return values


def check_blob(raw, binding, label):
    require(sha256(raw) == binding["sha256"], label + " SHA256 mismatch")
    require(git_hash("blob", raw) == binding["git_blob"], label + " Git blob mismatch")
    require(len(raw) == binding["bytes"], label + " byte length mismatch")


def pick_metadata(raw, kind, expected):
    obj = json_object(raw)
    if kind == "jobs":
        rows = obj["jobs"] if "jobs" in obj else [obj]
        hits = [x for x in rows if x.get("id") == expected["job_id"]]
        require(len(hits) == 1, "expected exactly one bound job")
        return hits[0]
    if kind == "artifact":
        rows = obj["artifacts"] if "artifacts" in obj else [obj]
        hits = [x for x in rows if x.get("id") == expected["artifact_id"]]
        require(len(hits) == 1, "expected exactly one bound artifact")
        return hits[0]
    return obj


def authenticate(expected, archive_path, metadata_paths):
    pending = [key for key in ("harness_commit", "run_id", "run_attempt", "job_id", "artifact_id",
                               "artifact_sha256", "artifact_bytes") if expected.get(key) is None]
    pending += ["official " + key + " metadata" for key in ("run", "jobs", "artifact")
                if not expected.get("metadata_observations", {}).get(key)]
    if pending:
        raise Pending("Not bound yet: " + ", ".join(pending))
    require(expected.get("status") == "BOUND_COMPLETED_RUN", "expected file is not bound to a completed run")
    require(expected["candidate_commit"] == "df01ae97c719bb50a537574cd864fbdf64811937", "wrong registered source candidate")
    require(expected["candidate_tree"] == "04db2202fc267924efa23550cf9a5fc0b875f865" and expected["candidate_parent"] == "5ccabd17786ad904144c19c607da8bed003b0b14", "wrong registered candidate tree or parent")
    require(expected["harness_commit"] == "f61d14afde1cf26626533fac6fa94eaeb92f6773", "wrong registered hosted harness")
    require((expected["run_id"], expected["run_attempt"], expected["job_id"]) == (48442211025, 1, 148796572318), "wrong registered hosted run/job")
    require(expected["hosted_workflow"]["git_blob"] == "9c0fccfd0d0c4dbf17f566b1402ca8800a029470", "hosted workflow differs from the independently fetched committed blob")
    require(len(expected["sources"]) == 195, "expected source count must be 195")
    require(len(expected["roots"]) == 45 and len(set(expected["roots"])) == 45, "expected root count must be 45")
    require(expected["checker"]["git_blob"] == "8d1d7c06e7e209cd7bf9c0cb0138d21f540de870", "checker differs from the unchanged original")
    require(expected["checker"]["sha256"] == "ef5bbf10d80944c0fbdf52650cf9ac39577d6e62c23d03fc2779e9c06d5475d8", "checker SHA differs from the unchanged original")
    require(expected["strict_flags"] == ["-j1", "-DElab.async=false", "-DwarningAsError=true"], "strict compiler flags changed")
    require(expected["permitted_axioms"] == ["propext", "Classical.choice", "Quot.sound"], "axiom allowlist changed")

    records, metadata_file_hashes = {}, {}
    for kind, path in metadata_paths.items():
        raw = path.read_bytes()
        records[kind] = pick_metadata(raw, kind, expected)
        observation = expected["metadata_observations"][kind]
        require(canonical_json_hash(records[kind]) == observation["canonical_json_sha256"],
                kind + " metadata differs from the separately recorded official API observation")
        require(observation["url"].startswith("https://api.github.com/repos/" + expected["repository"] + "/actions/"),
                kind + " metadata URL is outside the expected official repository API")
        require(bool(observation.get("observed_at_utc")), kind + " metadata observation lacks a timestamp")
        metadata_file_hashes[kind] = sha256(raw)
    run, job, artifact = records["run"], records["jobs"], records["artifact"]
    require(run["id"] == expected["run_id"] and run["run_attempt"] == expected["run_attempt"], "wrong run or attempt")
    require(run["status"] == "completed" and run["conclusion"] == "success", "run is not completed success")
    require(run["head_sha"] == expected["harness_commit"], "run harness commit mismatch")
    require(run["head_branch"] == expected["harness_branch"] and run["event"] == "push", "wrong branch or trigger")
    require(run["path"] == expected["hosted_workflow"]["repository_path"], "wrong hosted workflow path")
    require(run["repository"]["full_name"] == expected["repository"], "wrong run repository")
    require(job["id"] == expected["job_id"] and job["run_id"] == expected["run_id"], "wrong job/run binding")
    require(job["run_attempt"] == expected["run_attempt"] and job["head_sha"] == expected["harness_commit"], "wrong job attempt or harness")
    require(job["name"] == "verify" and job["status"] == "completed" and job["conclusion"] == "success", "verification job is not completed success")
    require(bool(job.get("started_at")) and bool(job.get("completed_at")), "job timestamps missing")
    for name in expected["required_successful_steps"]:
        steps = [s for s in job["steps"] if s["name"] == name]
        require(len(steps) == 1 and steps[0]["status"] == "completed" and steps[0]["conclusion"] == "success",
                "required step did not complete successfully: " + name)
    require(artifact["id"] == expected["artifact_id"], "wrong artifact ID")
    require(artifact["name"] == f"erdos601-b239-{expected['run_id']}-{expected['run_attempt']}", "wrong artifact name")
    require(artifact["expired"] is False, "artifact is expired")
    require(artifact["workflow_run"]["id"] == expected["run_id"], "wrong artifact run")
    require(artifact["workflow_run"]["head_sha"] == expected["harness_commit"], "wrong artifact harness commit")
    archive = archive_path.read_bytes()
    archive_hash = sha256(archive)
    require(archive_hash == expected["artifact_sha256"], "archive differs from the bound official digest")
    require(artifact["digest"] == "sha256:" + archive_hash, "archive digest disagrees with GitHub metadata")
    require(len(archive) == expected["artifact_bytes"] == artifact["size_in_bytes"], "archive byte length disagrees with GitHub metadata")

    modules = {s["module"]: s for s in expected["sources"]}
    require(len(modules) == 195, "duplicate expected source modules")
    fixed = {"cache.log", "canonical.log", "donor-hashes.txt", "lean-exe.txt", "lean-path.txt",
             "lean-version.txt", "worker-source-commit.txt", "original-check.py", "sources.sha256",
             "source-workflow.yml", "CanonicalEHM.lean", "source-commit-object.txt", "checker-blob.txt"}
    required = fixed | {m + suffix for m in modules for suffix in (".json", ".log")} | {"sources/" + m + ".lean" for m in modules}
    results, all_audits = [], {}
    with zipfile.ZipFile(archive_path) as z:
        infos = z.infolist()
        names = [i.filename for i in infos]
        require(len(names) == len(set(names)), "duplicate ZIP paths")
        require(sum(i.file_size for i in infos) <= 64 * 1024 * 1024, "ZIP expands beyond the bounded receipt size")
        for item in infos:
            p = PurePosixPath(item.filename)
            require(not p.is_absolute() and ".." not in p.parts and "\\" not in item.filename,
                    "unsafe ZIP path: " + item.filename)
            require(not item.flag_bits & 1, "encrypted ZIP member")
            require(item.file_size <= 10 * 1024 * 1024, "oversized ZIP member")
            kind = stat.S_IFMT(item.external_attr >> 16)
            require(kind in (0, stat.S_IFREG, stat.S_IFDIR), "non-regular ZIP member")
            if item.is_dir():
                require(item.filename == "sources/", "unexpected ZIP directory")
        files = {i.filename for i in infos if not i.is_dir()}
        require(files == required, "ZIP member coverage mismatch; missing=" + repr(sorted(required - files)) + "; extra=" + repr(sorted(files - required)))
        raw = {name: z.read(name) for name in files}  # zipfile verifies every member CRC.
        decode = lambda name: raw[name].decode("utf-8")
        require(decode("worker-source-commit.txt").strip() == expected["candidate_commit"], "wrong recorded source candidate")
        require(decode("checker-blob.txt").strip() == expected["checker"]["git_blob"], "wrong recorded checker blob")
        check_blob(raw["original-check.py"], expected["checker"], "original checker")
        check_blob(raw["source-workflow.yml"], expected["source_workflow"], "source workflow")
        check_blob(raw["sources.sha256"], expected["source_manifest"], "source manifest")
        check_blob(raw["CanonicalEHM.lean"], expected["canonical_donor"], "canonical donor source")
        commit = raw["source-commit-object.txt"]
        require(git_hash("commit", commit) == expected["candidate_commit"], "candidate commit object hash mismatch")
        header = commit.split(b"\n\n", 1)[0]
        require(re.findall(rb"(?m)^tree ([0-9a-f]{40})$", header) == [expected["candidate_tree"].encode()], "wrong candidate tree")
        require(re.findall(rb"(?m)^parent ([0-9a-f]{40})$", header) == [expected["candidate_parent"].encode()], "wrong candidate parent")
        require(decode("lean-version.txt").strip() == expected["lean_version"], "Lean compiler identity mismatch")
        require(decode("lean-exe.txt").strip() == expected["lean_executable"], "Lean executable path mismatch")
        require(sha256(raw["lean-path.txt"]) == expected["lean_path_sha256"], "pinned Lean search path changed")
        manifest = parsed_manifest(raw["sources.sha256"])
        require(manifest == {m + ".lean": s["sha256"] for m, s in modules.items()}, "manifest does not bind the exact 195 sources")
        donor_lines = decode("donor-hashes.txt").splitlines()
        require(len(donor_lines) == 2 and donor_lines[0] == expected["canonical_donor"]["sha256"] + "  " + expected["canonical_donor"]["runtime_path"], "canonical donor hash record mismatch")
        require(re.fullmatch(r"[0-9a-f]{64}  stage/CanonicalEHM\.olean", donor_lines[1]) is not None, "canonical object hash report missing")
        require(raw["cache.log"] and raw["canonical.log"], "prerequisite logs missing or empty")

        graph = {}
        allowed = set(expected["permitted_axioms"])
        row_keys = {"module", "source_commit", "source_sha256", "local_imports", "accepted", "command", "exit",
                    "audits", "expected_audits", "stdout_sha256", "olean_sha256", "olean_bytes"}
        for name, binding in modules.items():
            source = raw["sources/" + name + ".lean"]
            check_blob(source, binding, name + " source")
            code = source_code(source.decode("utf-8"))
            require(FORBIDDEN.search(code) is None, "forbidden Lean token in " + name)
            imports = IMPORTS.findall(code)
            require(imports == binding["imports"], "source imports differ for " + name)
            local = [x for x in imports if x in modules]
            graph[name] = local
            audits = AUDITS.findall(code)
            require(audits == binding["expected_audits"], "source audit declarations differ for " + name)
            require(len(audits) == len(set(audits)), "duplicate audit declaration in " + name)
            row = json_object(raw[name + ".json"])
            require(set(row) == row_keys, "missing/blocked/unexpected result fields for " + name)
            require(row["module"] == name and row["source_commit"] == expected["candidate_commit"], "module/source candidate mismatch for " + name)
            require(row["source_sha256"] == binding["sha256"], "compiler source digest mismatch for " + name)
            require(row["local_imports"] == local, "dependency report mismatch for " + name)
            require(row["accepted"] is True and type(row["exit"]) is int and row["exit"] == 0, "module failed, blocked, or was not accepted: " + name)
            command = [expected["lean_executable"], *expected["strict_flags"], "--root=" + expected["stage_path"], "-o", name + ".olean", name + ".lean"]
            require(row["command"] == command, "strict compiler command differs for " + name)
            log_raw = raw[name + ".log"]
            require(row["stdout_sha256"] == sha256(log_raw), "compiler log digest mismatch for " + name)
            log = log_raw.decode("utf-8")
            require(DIAGNOSTIC.search(log) is None, "compiler diagnostic remains in " + name)
            reports = {}
            for match in AUDIT_REPORT.finditer(log):
                decl, text = match.groups()
                require(decl not in reports, "duplicate axiom report in " + name)
                axioms = [v.strip() for v in (text or "").split(",") if v.strip()]
                require(len(axioms) == len(set(axioms)) and set(axioms) <= allowed, "forbidden or duplicate axiom in " + name + ":" + decl)
                reports[decl] = axioms
            require(row["expected_audits"] == audits, "compiler expected audits differ for " + name)
            require(set(reports) == set(audits) and row["audits"] == reports, "incomplete or inconsistent axiom reports for " + name)
            require(isinstance(row["olean_sha256"], str) and HEX64.fullmatch(row["olean_sha256"]) is not None, "missing compiler-reported object hash for " + name)
            require(type(row["olean_bytes"]) is int and row["olean_bytes"] >= 5, "invalid compiler-reported object length for " + name)
            if name in expected["roots"]:
                require(bool(audits), "requested root lacks an axiom audit: " + name)
            all_audits[name] = reports
            results.append({"module": name, "source_git_blob": binding["git_blob"], "source_sha256": binding["sha256"],
                            "source_origin": binding["origin"], "accepted": True, "exit": 0,
                            "log_sha256": sha256(log_raw), "audits": reports,
                            "reported_olean_sha256": row["olean_sha256"], "reported_olean_bytes": row["olean_bytes"]})
        visited, visiting = set(), set()
        def visit(name):
            require(name in graph, "missing root/dependency: " + name)
            require(name not in visiting, "cyclic source dependency: " + name)
            if name in visited:
                return
            visiting.add(name)
            for dependency in graph[name]:
                visit(dependency)
            visiting.remove(name); visited.add(name)
        for name in expected["roots"]:
            visit(name)
        require(visited == set(modules), "the 45 requested roots do not cover all 195 modules")

    return {"status": "ACCEPTED_HOSTED_STRICT_COMPILATION", "accepted": True,
            "verified_at_utc": datetime.now(timezone.utc).isoformat(),
            "coverage": "Exact GitHub run/artifact, 195 independently bound archived source files, unchanged checker, strict compiler commands, complete declaration axiom audits for all modules and all 45 roots.",
            "limitations": ["This verifier does not execute Lean or a separate leanchecker replay.",
                            "Compiled object files are not included in this archive; their hashes and lengths are authenticated reports from the unchanged checker, not independently rehashed object bytes.",
                            "Candidate-commit metadata in every module is the workflow PROOF_SHA; pinned prerequisite source origins are separately recorded per file.",
                            "Formal Conjectures, Mathlib and compiler pins are authenticated through the bound workflow and successful prerequisite steps; their complete installed trees are not archived."],
            "repository": expected["repository"], "candidate_commit": expected["candidate_commit"],
            "candidate_tree": expected["candidate_tree"], "candidate_parent": expected["candidate_parent"],
            "harness_commit": expected["harness_commit"], "run_id": expected["run_id"], "run_attempt": expected["run_attempt"],
            "job_id": expected["job_id"], "run_url": run["html_url"], "job_url": job["html_url"],
            "artifact_id": artifact["id"], "artifact_name": artifact["name"], "archive_sha256": archive_hash,
            "archive_bytes": len(archive), "archive_regular_files": len(required), "all_member_crcs_checked": True,
            "metadata_observations": expected["metadata_observations"], "metadata_file_sha256": metadata_file_hashes,
            "pins": expected["pins"], "checker": expected["checker"], "hosted_workflow": expected["hosted_workflow"],
            "source_workflow": expected["source_workflow"], "source_manifest": expected["source_manifest"],
            "strict_flags": expected["strict_flags"], "permitted_axioms": expected["permitted_axioms"],
            "accepted_modules": len(results), "failed_modules": 0, "blocked_modules": 0,
            "audited_roots": expected["roots"], "declaration_audit_count": sum(len(v) for v in all_audits.values()),
            "files": results, "credits": expected["credits"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("run_metadata", type=Path)
    parser.add_argument("jobs_metadata", type=Path)
    parser.add_argument("artifact_metadata", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--expected", type=Path, default=Path(__file__).with_name("expected.json"))
    args = parser.parse_args()
    expected_raw = args.expected.read_bytes()
    expected = json_object(expected_raw)
    try:
        receipt = authenticate(expected, args.archive, {"run": args.run_metadata, "jobs": args.jobs_metadata, "artifact": args.artifact_metadata})
        status = 0
    except Pending as error:
        receipt = {"status": "PENDING", "accepted": False, "reason": str(error)}
        status = 2
    except (Rejected, KeyError, ValueError, TypeError, OSError, zipfile.BadZipFile) as error:
        receipt = {"status": "REJECTED", "accepted": False, "reason": str(error)}
        status = 1
    receipt["expected_sha256"] = sha256(expected_raw)
    receipt["authenticator_sha256"] = sha256(Path(__file__).read_bytes())
    args.output.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({"status": receipt["status"], "accepted": receipt["accepted"], "output": str(args.output), "reason": receipt.get("reason")}, ensure_ascii=False))
    raise SystemExit(status)


if __name__ == "__main__":
    main()
