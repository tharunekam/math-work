"""Independently bind one immutable stock-run ZIP to saved GitHub API metadata.

Reads ZIP members as streams; only small native-checker evidence is extracted.
This audits the recorded hosted execution, and does not execute Lean itself.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import zipfile


RUN = 48909269434
ATTEMPT = 1
HEAD = "b0a90f11ecddb5efa104d38fa3f1b9d457638b5c"
WORKFLOW = 450560522
JOB = 150420133342
PINS = {
    "check.py": "ef051f3ef828c7564e292a96ac346f249c83eed9b0872881ce0a65e760f79f03",
    "request.json": "c10a4689d42b4f13538572849d0ac8deecb2f102f830089dbd1d6322ae2d5590",
    "a325480-pr227235-stock-l8f5.yml": "191654c8eda90272d37ae0c25f3580efd4e7f0f9355b49839d093eec2d2dee12",
}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("zip", type=Path)
    cli.add_argument("--metadata", type=Path, default=Path(__file__).resolve().parent)
    args = cli.parse_args()
    root = args.metadata
    report = {"schema": "a325480-pr227235-independent-stock-audit-v1",
              "auditor_sha256": digest(Path(__file__).resolve()),
              "observed_utc": datetime.now(timezone.utc).isoformat(),
              "stock_accepted": False, "external_artifact_authenticated": False,
              "run_id": RUN, "run_attempt": ATTEMPT, "head_sha": HEAD,
              "new_lean_execution": False, "publication_performed": False, "merge_performed": False}
    try:
        metadata = {}
        for name in ("run-final.json", "jobs-final.json", "artifact.json"):
            metadata[name] = json.loads((root / name).read_bytes())
        run, jobs, artifact = [metadata[n] for n in ("run-final.json", "jobs-final.json", "artifact.json")]
        report["metadata_sha256"] = {n: digest(root / n) for n in metadata}
        need(run["id"] == RUN and run["run_attempt"] == ATTEMPT and run["head_sha"] == HEAD,
             "Run, attempt or head mismatch")
        need(run["workflow_id"] == WORKFLOW and run["event"] == "push"
             and run["repository"]["full_name"] == "tharunekam/math-work", "Wrong source workflow")
        need(run["status"] == "completed", "Run is not complete")
        matches = [j for j in jobs["jobs"] if j["id"] == JOB and j["name"] == "pr227235-stock"]
        need(len(matches) == 1 and matches[0]["run_id"] == RUN, "Wrong stock job")
        job = matches[0]
        need(job["status"] == "completed", "Stock job is not complete")
        need(artifact["name"] == f"a325480-pr227235-stock-l8f5-{RUN}-{ATTEMPT}"
             and artifact["expired"] is False, "Wrong or expired artifact")
        origin = artifact["workflow_run"]
        need(origin["id"] == RUN and origin["head_sha"] == HEAD
             and origin["head_branch"] == run["head_branch"], "Artifact has another origin")
        zip_sha = digest(args.zip)
        need(artifact["digest"] == "sha256:" + zip_sha
             and artifact["size_in_bytes"] == args.zip.stat().st_size, "ZIP digest or size mismatch")
        report.update(external_artifact_authenticated=True, artifact_id=artifact["id"],
                      artifact_sha256=zip_sha, artifact_bytes=args.zip.stat().st_size,
                      run_conclusion=run["conclusion"], job_conclusion=job["conclusion"])
        source_names = {"check.py": "source-check.py", "request.json": "source-request.json",
                        "a325480-pr227235-stock-l8f5.yml": "source-workflow.yml"}
        for name, local in source_names.items():
            need(digest(root / local) == PINS[name], "Independent committed harness source differs: " + name)
        request = json.loads((root / "source-request.json").read_bytes())
        with zipfile.ZipFile(args.zip) as archive:
            infos = archive.infolist()
            need(len(infos) == len({i.filename for i in infos}), "Duplicate ZIP member")
            names = {i.filename for i in infos if not i.is_dir()}
            for info in infos:
                rel = PurePosixPath(info.filename)
                need(not rel.is_absolute() and ".." not in rel.parts and "\\" not in info.filename,
                     "Unsafe ZIP path")
                need(not stat.S_ISLNK(info.external_attr >> 16), "Symlinked ZIP member")
            summary_names = [n for n in names if n.endswith("/result/summary.json") or n == "summary.json"]
            need(len(summary_names) == 1, "No unique stock driver summary; inspect setup logs")
            prefix = summary_names[0][:-len("summary.json")]

            def raw(name):
                return archive.read(prefix + name)

            def read_json(name):
                return json.loads(raw(name))

            def fingerprint(name):
                info = archive.getinfo(prefix + name)
                h = hashlib.sha256()
                g = hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
                with archive.open(info) as stream:
                    for block in iter(lambda: stream.read(1024 * 1024), b""):
                        h.update(block)
                        g.update(block)
                return {"bytes": info.file_size, "sha256": h.hexdigest(), "git_blob": g.hexdigest()}

            sums = {}
            for line in raw("SHA256SUMS").decode().splitlines():
                match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
                need(match is not None and match[2] not in sums, "Malformed checksum inventory")
                sums[match[2]] = match[1]
            members = {n[len(prefix):] for n in names if n.startswith(prefix)} - {"SHA256SUMS"}
            need(members == set(sums), "Result checksum inventory is incomplete")
            for name, sha in sums.items():
                need(fingerprint(name)["sha256"] == sha, "Result checksum mismatch: " + name)
            report["checksummed_result_files"] = len(sums)
            summary = read_json("summary.json")
            report["summary_sha256"] = sums["summary.json"]
            need(summary["schema"] == "a325480-pr227235-stock-receipt-v1"
                 and summary["github_sha"] == summary.get("driver_checkout_commit") == HEAD
                 and str(summary["github_run_id"]) == str(RUN)
                 and str(summary["github_run_attempt"]) == str(ATTEMPT), "Wrong summary origin")
            need(summary["session"] == request["session"] and summary["scope"] == request["scope"]
                 and summary["pr_url"] == request["author"]["pr_url"]
                 and summary["author"] == "adammcarter", "Wrong attribution or scope")
            need(summary["publication_performed"] is False and summary["merge_performed"] is False,
                 "Unexpected external action in receipt")
            for key, name in (("driver_sha256", "check.py"), ("request_sha256", "request.json"),
                              ("workflow_sha256", "a325480-pr227235-stock-l8f5.yml")):
                need(summary[key] == PINS[name] == fingerprint("provenance/" + name)["sha256"],
                     "Hosted source does not match independent committed source: " + name)
            extracted = root / "checker-evidence"
            extracted.mkdir(exist_ok=True)
            for name in ("summary.json", "verdict.json", "stock.stdout", "stock.stderr", "stock.resources",
                         "runtime.json", "SHA256SUMS", "setup/memory-after-swap.txt", "setup/lean-version.txt"):
                if prefix + name in names:
                    destination = extracted / name
                    destination.parent.mkdir(exist_ok=True, parents=True)
                    destination.write_bytes(raw(name))
            if not summary["stock_accepted"]:
                report.update(stock_failure=summary.get("failure"), complete=summary["complete"],
                              stock_exit_code=summary.get("stock_command", {}).get("exit_code"),
                              verdict=summary.get("verdict"),
                              status="Authenticated failed hosted run; no proof acceptance")
                return 2
            need(run["conclusion"] == job["conclusion"] == "success", "Accepted receipt in failed job")
            need(summary["complete"] is True and summary["failure"] is None, "Incomplete success receipt")
            need(summary["execution_policy"] == request["execution"], "Stock execution policy changed")
            expected_inputs = request["upstream"]["trusted_files"] + request["canonical"]
            need(set(summary["inputs_before"]) == {p["path"] for p in expected_inputs}
                 and summary["inputs_before"] == summary["inputs_after"], "Stock input snapshots differ")
            for pin in expected_inputs:
                got = fingerprint("inputs/upstream/" + pin["path"])
                need(got == summary["inputs_before"][pin["path"]], "Input fingerprint differs")
                need(got["git_blob"] == pin["git_blob"] and got["bytes"] == pin["bytes"]
                     and ("sha256" not in pin or got["sha256"] == pin["sha256"]), "Upstream source pin differs")
            source = {k: request["author"][k] for k in ("bytes", "git_blob", "sha256")}
            need(fingerprint("inputs/author-proof.lean") == summary["author_source"] == source,
                 "Original author's proof differs")
            runtime = read_json("runtime.json")
            need(runtime == summary["runtime"], "Runtime receipt differs")
            for key in ("compiler_sha256", "lake_sha256", "leanchecker_sha256", "lake_manifest_sha256",
                        "mathlib_commit"):
                need(runtime[key] == request["runtime"][key], "Runtime identity differs: " + key)
            need(runtime["formal_commit"] == request["runtime"]["commit"]
                 and "version 4.33.1," in runtime["version"]
                 and request["runtime"]["lean_commit"] in runtime["version"], "Wrong runtime version")
            lock = read_json("runtime-before/lake-manifest.json")
            need(runtime["packages"] == [{"name": p["name"], "rev": p["rev"]} for p in lock["packages"]]
                 and fingerprint("runtime-before/lake-manifest.json")["sha256"] == runtime["lake_manifest_sha256"],
                 "Package-lock evidence differs")
            need(raw("runtime-before/lean-toolchain").decode().strip() == "leanprover/lean4:v4.33.1"
                 and raw("runtime-after/lean-toolchain") == raw("runtime-before/lean-toolchain")
                 and raw("runtime-after/lake-manifest.json") == raw("runtime-before/lake-manifest.json"),
                 "Toolchain or package lock changed")
            record = summary["stock_command"]
            command = record["argv"]
            need(len(command) == 4 and command[:3] == ["bash", "tools/check.sh", request["author"]["path"]]
                 and PurePosixPath(command[3]).is_absolute()
                 and PurePosixPath(command[3]).name == "verdict.json", "Wrong stock checker command")
            result_root = PurePosixPath(command[3]).parent
            need(record["executed_argv"] == ["/usr/bin/time", "-v", "-o", str(result_root / "stock.resources"),
                 "timeout", "--kill-after=30s", "3600s", *command], "Wrong outer resource wrapper")
            cwd = PurePosixPath(record["cwd"])
            need(cwd.is_absolute() and cwd.name == "upstream"
                 and record["environment"]["OMA_FC"] == str(cwd.parent / "formal")
                 and set(record["environment"]) == {"OMA_FC", "OMA_NO_LOCAL_CHECKS"}, "Wrong stock context")
            need(record["exit_code"] == 0 and record["seconds"] > 0, "Stock checker did not exit zero")
            for key, name in (("stdout_sha256", "stock.stdout"), ("stderr_sha256", "stock.stderr"),
                              ("resources_sha256", "stock.resources")):
                need(record[key] == fingerprint(name)["sha256"], "Checker stream/resource digest differs")
            need(re.search(r"^\s*Exit status: 0\s*$", raw("stock.resources").decode(), re.M), "GNU time exit differs")
            verdict = read_json("verdict.json")
            need(verdict == summary["verdict"] and fingerprint("verdict.json")["sha256"] == summary["verdict_sha256"],
                 "Original stock verdict differs")
            need(verdict["file"] == request["author"]["path"] and verdict["ok"] is True and verdict["errors"] == [],
                 "Stock linter did not accept the exact source")
            for key in ("type", "problem", "theorem", "imports", "target", "verdict", "reason"):
                need(verdict[key] == request["expected"][key], "Stock verdict target/result differs: " + key)
            log = verdict["log"]
            need("OMA guard: ok" in log and "sorryAx" not in log, "Missing guard or admission in report")
            axioms = re.findall(r"'OMA\.solution'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
            need(len(axioms) == 1, "Missing unique original theorem axiom report")
            axioms = [a.strip() for a in axioms[0].split(",") if a.strip()]
            need(axioms == summary["axioms"] and set(axioms) <= set(request["expected"]["allowed_axioms"]),
                 "Unexpected recursive theorem axiom")
            for pin in request["canonical"]:
                record = summary["canonical_evidence"][pin["module"]]
                rel = pin["module"].replace(".", "/")
                need(record["source_present"] is True and fingerprint("canonical/" + rel + ".lean") == record["source"]
                     and record["source"]["sha256"] == pin["sha256"], "Canonical source differs")
                primary = rel.split("/")[-1] + ".olean"
                need(primary in record["objects"], "Canonical native object missing")
                actual_objects = {PurePosixPath(n).name for n in names
                                  if n.startswith(prefix + "canonical/" + rel + ".olean")}
                need(actual_objects == set(record["objects"]), "Canonical object/sidecar inventory differs")
                for name, identity in record["objects"].items():
                    need(PurePosixPath(name).name == name and name.startswith(primary), "Unexpected object member")
                    need(fingerprint("canonical/" + str(PurePosixPath(rel).parent / name)) == identity,
                         "Canonical object/sidecar fingerprint differs")
                with archive.open(prefix + "canonical/" + rel + ".olean") as stream:
                    need(stream.read(5) == b"olean", "Invalid native-object header")
                if "lake_trace" in record:
                    need(fingerprint("canonical/" + rel + ".trace") == record["lake_trace"], "Lake trace differs")
            report.update(stock_accepted=True, status="Authenticated current stock acceptance of original prior filing",
                          author="adammcarter", pr_url=request["author"]["pr_url"],
                          proof_sha256=source["sha256"], exact_target=request["expected"]["target"],
                          axioms=axioms, stock_seconds=summary["stock_command"]["seconds"],
                          trusted_source_files=len(expected_inputs), canonical_modules=len(request["canonical"]),
                          evidence_limit="Full outer checker streams retained; unchanged stock checker preserves only its last 6000 inner Lean-log characters in verdict.json")
        return 0
    except Exception as error:
        report.update(audit_failure=str(error), status="Acceptance not authenticated")
        return 1
    finally:
        (root / "independent-audit.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    raise SystemExit(main())
