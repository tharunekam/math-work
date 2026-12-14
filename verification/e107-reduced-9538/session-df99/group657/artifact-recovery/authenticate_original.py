#!/usr/bin/env python3
"""Reauthenticate one original Group657 artifact with the unchanged frozen reader. No Lean."""
import argparse, base64, hashlib, json, os, shutil, subprocess, sys, time, traceback
import urllib.error, urllib.parse, urllib.request
from datetime import datetime, timezone
from pathlib import Path, PurePosixPath

REQUEST_SHA256 = "a68a9f096a9ab142804560bcf1fc200e8fb039fa9d1fd1183e597b42c0598870"

def now():
    return datetime.now(timezone.utc).isoformat()

def sha(data):
    return hashlib.sha256(data).hexdigest()

def fp(data):
    return {"bytes": len(data), "sha256": sha(data),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

def strict(data):
    def pairs(items):
        result = {}
        for key, value in items:
            if key in result:
                raise ValueError("Duplicate JSON field")
            result[key] = value
        return result
    def bad(value):
        raise ValueError("Nonfinite JSON")
    return json.loads(data, object_pairs_hook=pairs, parse_constant=bad)

def need(condition, message):
    if not condition:
        raise ValueError(message)

def safe_relative(name):
    need(isinstance(name, str) and name and not name.startswith("/")
         and PurePosixPath(name).as_posix() == name
         and all(x not in ("", ".", "..") for x in name.split("/"))
         and "\\" not in name and ":" not in name
         and not any(ord(c) < 32 or ord(c) == 127 for c in name), "Unsafe relative path")
    return name

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(encode(value))

def regular(path):
    need(path.is_file() and not path.is_symlink(), "Expected regular file: " + path.name)
    return path.read_bytes()

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, response, code, message, headers, newurl):
        return None

def download_host(url):
    value = urllib.parse.urlsplit(url)
    host = value.hostname or ""
    need(value.scheme == "https" and value.username is None and value.password is None
         and not value.fragment and value.port in (None, 443)
         and (host.endswith(".blob.core.windows.net")
              or host.endswith(".githubusercontent.com")
              or host.endswith(".s3.amazonaws.com")),
         "Unexpected artifact download host")
    return host

class SafeDownloadRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, response, code, message, headers, newurl):
        download_host(newurl)
        # This separate unauthenticated opener never receives the GitHub token.
        return super().redirect_request(req, response, code, message, headers, newurl)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    repo = args.repository.resolve()
    out = args.output.resolve()
    need(not out.exists(), "Result directory already exists")
    out.mkdir(parents=True)
    started = now()
    result = {"schema": "e107-group657-hosted-artifact-recovery-result-v1",
              "session": "sess-20261214-0410-df99", "started_utc": started,
              "complete": False, "reader_complete": False, "package_complete": False,
              "failure": None, "new_lean_execution": False, "group657_closed": False,
              "root_problem_proved": False, "publication_performed": False}
    host = {key: os.environ.get(key) for key in
            ("GITHUB_REPOSITORY", "GITHUB_REF", "GITHUB_SHA", "GITHUB_RUN_ID",
             "GITHUB_RUN_ATTEMPT", "GITHUB_JOB", "GITHUB_EVENT_NAME")}
    result["host"] = host
    sanitized_env = {key: value for key, value in os.environ.items()
                     if key not in ("GH_TOKEN", "GITHUB_TOKEN", "ACTIONS_RUNTIME_TOKEN")}
    command_index = 0

    def command(argv, label, timeout, stdout_path=None, stderr_path=None):
        nonlocal command_index
        command_index += 1
        stdout_path = stdout_path or out / "setup" / (label + ".stdout")
        stderr_path = stderr_path or out / "setup" / (label + ".stderr")
        stdout_path.parent.mkdir(parents=True, exist_ok=True)
        record = {"argv": argv, "started_utc": now(), "completed": False,
                  "exit_code": None, "timed_out": False}
        tick = time.monotonic()
        with stdout_path.open("wb") as stdout, stderr_path.open("wb") as stderr:
            try:
                child = subprocess.run(argv, stdout=stdout, stderr=stderr,
                                       env=sanitized_env, timeout=timeout, check=False)
                record.update(completed=True, exit_code=child.returncode)
            except subprocess.TimeoutExpired:
                record["timed_out"] = True
        record.update(finished_utc=now(), seconds=time.monotonic() - tick,
                      stdout=stdout_path.relative_to(out).as_posix(),
                      stderr=stderr_path.relative_to(out).as_posix(),
                      stdout_sha256=sha(regular(stdout_path)),
                      stderr_sha256=sha(regular(stderr_path)))
        save(out / "setup" / (label + ".json"), record)
        return record

    def git_bytes(*arguments):
        return subprocess.check_output(["git", "-C", str(repo), *arguments],
                                       env=sanitized_env, stderr=subprocess.DEVNULL,
                                       timeout=90)

    try:
        request_path = Path(__file__).resolve().with_name("request.json")
        request_bytes = regular(request_path)
        need(sha(request_bytes) == REQUEST_SHA256, "Frozen request differs")
        request = strict(request_bytes)
        need(request["schema"] == "e107-group657-hosted-original-artifact-reauthentication-v1",
             "Wrong request schema")
        need(os.environ.get("GITHUB_ACTIONS") == "true"
             and host["GITHUB_REPOSITORY"] == request["repository"]
             and host["GITHUB_REF"] == "refs/heads/" + request["branch"]
             and host["GITHUB_EVENT_NAME"] == "push", "Wrong hosted repository/event/branch")
        need(git_bytes("rev-parse", "HEAD").decode().strip() == host["GITHUB_SHA"],
             "Actual checkout differs from hosted head")
        active_workflow = regular(repo / request["workflow_path"])
        need(active_workflow == regular(repo / request["frozen_workflow_path"]),
             "Active workflow differs from frozen exact copy")
        inputs = out / "inputs"
        inputs.mkdir()
        for source, dest in [(Path(__file__).resolve(), "authenticate_original.py"),
                             (request_path, "request.json"),
                             (repo / request["workflow_path"], "workflow.yml")]:
            (inputs / dest).write_bytes(regular(source))
        result["controller_inputs"] = {p.name: fp(regular(p)) for p in sorted(inputs.iterdir())}
        reader_dir = repo / request["reader_directory"]
        inventory_bytes = regular(repo / request["reader_inventory_path"])
        need(sha(inventory_bytes) == request["reader_inventory_sha256"],
             "Immutable recovered-reader inventory differs")
        inventory = strict(inventory_bytes)
        names = {safe_relative(row["path"]) for row in inventory}
        need(len(names) == len(inventory), "Duplicate reader inventory path")
        actual_names = {p.relative_to(reader_dir).as_posix()
                        for p in reader_dir.rglob("*") if p.is_file()}
        need(actual_names == names,
             "Reader recovery file set differs")
        for row in inventory:
            need(fp(regular(reader_dir / row["path"])) ==
                 {k: row[k] for k in ("bytes", "sha256", "git_blob")},
                 "Recovered-reader file differs: " + row["path"])
        reader = reader_dir / "authenticate.py"
        packager = reader_dir / "package_success.py"
        need(sha(regular(reader)) == request["reader_sha256"], "Frozen reader differs")
        need(sha(regular(packager)) == request["packager_sha256"], "Frozen packager differs")
        for name, digest in request["frozen_inputs"].items():
            need(sha(regular(reader_dir / "frozen-gate" / name)) == digest,
                 "Frozen reader input differs: " + name)
        for commit, label in [(request["reader_checkpoint"], "fetch-reader-checkpoint"),
                              (request["source_run"]["activation_commit"], "fetch-original-activation")]:
            fetched = command(["git", "-C", str(repo), "-c", "credential.helper=",
                               "-c", "http.extraheader=", "fetch", "--no-tags",
                               "--filter=blob:none", "--depth=1",
                               "https://github.com/tharunekam/math-work.git", commit],
                              label, request["timeout_seconds"]["git_fetch"])
            need(fetched["completed"] and fetched["exit_code"] == 0, "Pinned commit fetch failed")
            need(git_bytes("rev-parse", commit + "^{commit}").decode().strip() == commit,
                 "Fetched commit identity differs")
        need(git_bytes("show", request["reader_checkpoint"] + ":" + request["reader_inventory_path"]) ==
             inventory_bytes, "Reader inventory differs from fixed checkpoint")
        cached = []
        for name in sorted(actual_names):
            path = request["reader_directory"] + "/" + name
            value = git_bytes("show", request["reader_checkpoint"] + ":" + path)
            need(value == regular(reader_dir / name), "Reader checkpoint bytes differ")
            cached.append({"commit": request["reader_checkpoint"], "path": path, **fp(value)})
        source_request = strict(regular(reader_dir / "frozen-gate/source-request.json"))
        activation = request["source_run"]["activation_commit"]
        gate = request["source_gate_path"]
        need(git_bytes("rev-parse", activation + ":" + gate).decode().strip() ==
             request["source_gate_tree"], "Original gate tree differs")
        gate_paths = [name.decode() for name in
                      git_bytes("ls-tree", "-rz", "--name-only", activation, "--", gate).split(b"\0") if name]
        need(len(gate_paths) == request["source_gate_files"], "Original gate inventory differs")
        source_rows = source_request["stages"] + source_request["validation_sources"]
        need(len(source_rows) == request["source_candidates"], "Original source inventory differs")
        paths = sorted(set(gate_paths + [r["source_path"] for r in source_rows] +
                           [source_request["workflow_path"]]))
        for path in paths:
            value = git_bytes("show", activation + ":" + path)
            cached.append({"commit": activation, "path": path, **fp(value)})
        cache_map = {r["path"]: r for r in cached if r["commit"] == activation}
        for row in source_rows:
            need(all(cache_map[row["source_path"]][k] == row[k]
                     for k in ("bytes", "sha256", "git_blob")),
                 "Actual original source differs: " + row["id"])
        save(out / "setup/immutable-git-inputs.json", cached)
        sanitized_env["GIT_NO_LAZY_FETCH"] = "1"
        actual = out / "actual"
        metadata = actual / "metadata"
        metadata.mkdir(parents=True)
        token = os.environ.get("GH_TOKEN")
        need(isinstance(token, str) and bool(token), "Missing read-only GitHub API token")
        api_base = "https://api.github.com/repos/" + request["repository"]
        opener = urllib.request.build_opener(NoRedirect())
        def api(url):
            need(url.startswith(api_base + "/actions/"), "Unexpected API URL")
            req = urllib.request.Request(url, headers={
                "Authorization": "Bearer " + token,
                "Accept": "application/vnd.github+json",
                "X-GitHub-Api-Version": "2022-11-28",
                "User-Agent": "e107-group657-artifact-reader"})
            return opener.open(req, timeout=request["timeout_seconds"]["metadata"])
        run = request["source_run"]
        provenance = []
        objects = {}
        for filename, endpoint in [
            ("run-final.json", "/actions/runs/" + str(run["id"])),
            ("jobs-final.json", "/actions/runs/" + str(run["id"]) + "/jobs?per_page=100"),
            ("artifacts-final.json", "/actions/runs/" + str(run["id"]) + "/artifacts?per_page=100")]:
            url = api_base + endpoint
            observed = now()
            with api(url) as response:
                data = response.read(4 * 1024 * 1024 + 1)
                need(len(data) <= 4 * 1024 * 1024, "Metadata response too large")
            objects[filename] = strict(data)
            (metadata / filename).write_bytes(data)
            provenance.append({"file": filename, "url": url, "observed_utc": observed, **fp(data)})
        terminal_run, terminal_jobs = objects["run-final.json"], objects["jobs-final.json"]
        need(terminal_run["id"] == run["id"] and terminal_run["run_attempt"] == run["attempt"]
             and terminal_run["head_sha"] == activation and terminal_run["workflow_id"] == run["workflow_id"]
             and terminal_run["status"] == "completed" and terminal_run["conclusion"] == "success",
             "Original run identity or terminal success differs")
        need(terminal_jobs["total_count"] == len(terminal_jobs["jobs"]) == 1
             and terminal_jobs["jobs"][0]["id"] == run["job_id"]
             and terminal_jobs["jobs"][0]["status"] == "completed"
             and terminal_jobs["jobs"][0]["conclusion"] == "success",
             "Original terminal job differs")
        artifacts = objects["artifacts-final.json"]
        need(artifacts["total_count"] == len(artifacts["artifacts"]) == 1,
             "Original artifact inventory differs")
        artifact = artifacts["artifacts"][0]
        wanted = request["source_artifact"]
        need(artifact["id"] == wanted["id"] and artifact["name"] == wanted["name"]
             and artifact["size_in_bytes"] == wanted["bytes"]
             and artifact["digest"] == "sha256:" + wanted["sha256"]
             and artifact["expired"] is False, "Original artifact identity differs")
        save(metadata / "artifact.json", artifact)
        save(metadata / "provenance.json", {
            "direct_api_responses": provenance, "selected_artifact_id": artifact["id"],
            "selection_source": "artifacts-final.json", "selected_object_reserialized": True})
        archive_api = api_base + "/actions/artifacts/" + str(wanted["id"]) + "/zip"
        need(artifact["archive_download_url"] == archive_api, "Original download endpoint differs")
        try:
            response = api(archive_api)
        except urllib.error.HTTPError as error:
            need(error.code in (301, 302, 303, 307, 308), "Artifact redirect request failed")
            location = error.headers.get("Location")
            error.close()
        else:
            response.close()
            raise ValueError("Expected separate unauthenticated artifact redirect")
        redirect_host = download_host(location)
        source_zip = out.parent / ("group657-original-" + host["GITHUB_RUN_ID"] + ".zip")
        need(not source_zip.exists(), "Original ZIP destination already exists")
        count, digest = 0, hashlib.sha256()
        with urllib.request.build_opener(SafeDownloadRedirect()).open(
                urllib.request.Request(location), timeout=request["timeout_seconds"]["download"]) as response:
            with source_zip.open("xb") as stream:
                while True:
                    block = response.read(1024 * 1024)
                    if not block:
                        break
                    count += len(block)
                    need(count <= wanted["bytes"], "Original ZIP exceeds exact size")
                    digest.update(block)
                    stream.write(block)
        need(count == wanted["bytes"] and digest.hexdigest() == wanted["sha256"],
             "Original ZIP byte count or SHA256 differs")
        save(out / "setup/download.json", {
            "api_url": archive_api, "redirect_target_host": redirect_host,
            "authorization_forwarded_to_storage": False, "signed_url_retained": False,
            "bytes": count, "sha256": digest.hexdigest(), "finished_utc": now()})
        argv = [sys.executable, str(reader), str(source_zip), "--metadata", str(metadata),
                "--repository", str(repo), "--activation-commit", activation,
                "--run-id", str(run["id"]), "--attempt", str(run["attempt"]),
                "--workflow-id", str(run["workflow_id"]), "--job-id", str(run["job_id"]),
                "--artifact-id", str(wanted["id"]), "--report", str(actual / "independent-audit.json"),
                "--text-output", str(actual / "authenticated-text")]
        execution = command(argv, "authenticate", request["timeout_seconds"]["reader"],
                            actual / "authenticate.stdout", actual / "authenticate.stderr")
        execution.update(host=host, reader_sha256=request["reader_sha256"],
                         original_artifact_sha256=wanted["sha256"], new_lean_execution=False)
        save(actual / "authenticator-execution.json", execution)
        need(execution["completed"] and execution["exit_code"] == 0,
             "Unchanged original-artifact reader did not exit successfully")
        audit = strict(regular(actual / "independent-audit.json"))
        need(audit["failure"] is None and audit["failed_checks"] == 0
             and all(audit[key] is True for key in
                     ("complete", "external_artifact_authenticated", "stock_sequence_accepted",
                      "strict_native_sequence_accepted", "group657_closed"))
             and all(audit[key] is False for key in
                     ("new_lean_execution", "root_problem_proved",
                      "all_990_canonical_leaves_proved", "publication_performed")),
             "Actual original-artifact acceptance missing")
        for key, value in request["required_counts"].items():
            actual_count = len(audit[key]) if key == "public_axiom_reports" else audit[key]
            need(actual_count == value, "Actual required count differs: " + key)
        result["reader_complete"] = True
        result["actual_reader_report"] = fp(regular(actual / "independent-audit.json"))
        package = out / "success-package"
        packed = command([sys.executable, str(packager), "--group", "657",
                          "--actual", str(actual), "--reader", str(reader), "--zip", str(source_zip),
                          "--out", str(package)], "package", request["timeout_seconds"]["packager"])
        need(packed["completed"] and packed["exit_code"] == 0, "Compact evidence packaging failed")
        need(sorted(p.name for p in package.iterdir()) == request["package_files"],
             "Compact package has an unexpected file set")
        completion = strict(regular(package / "COMPLETION.json"))
        need(completion["actual_new_report"] == result["actual_reader_report"]
             and completion["artifact_sha256"] == wanted["sha256"]
             and completion["actual_reader_sha256"] == request["reader_sha256"]
             and completion["new_lean_execution"] is False,
             "Compact package does not bind the actual new report")
        exported = []
        for name in request["package_files"]:
            data = regular(package / name)
            need(len(data) <= request["package_export"]["per_file_max_bytes"],
                 "Package export file size cap exceeded")
            exported.append({"path": name, **fp(data)})
        need(sum(row["bytes"] for row in exported) <= request["package_export"]["total_max_bytes"],
             "Package export total size cap exceeded")
        result.update(complete=True, package_complete=True, group657_closed=True,
                      package_inventory=exported, source_run=run, original_artifact=wanted)
    except Exception as error:
        # Never log an exception URL, signed query, token, or environment dump.
        message = str(error) if isinstance(error, ValueError) else type(error).__name__
        result["failure"] = message[:500]
    finally:
        result["finished_utc"] = now()
        save(out / "FINAL.json", result)
        inventory = []
        for path in sorted(out.rglob("*")):
            if path.is_file():
                need(not path.is_symlink(), "Unexpected output symlink")
                inventory.append({"path": path.relative_to(out).as_posix(), **fp(path.read_bytes())})
        save(out / "OUTPUT_INVENTORY.json", inventory)
        (out / "SHA256SUMS").write_text("".join(
            row["sha256"] + "  " + row["path"] + "\n" for row in inventory)
            + sha(regular(out / "OUTPUT_INVENTORY.json")) + "  OUTPUT_INVENTORY.json\n")
    if not result["complete"]:
        print(json.dumps({"status": "AUTHENTICATION_OR_PACKAGING_FAILED",
                          "failure": result["failure"], "new_lean_execution": False}), flush=True)
        return 1
    # A complete log export is permitted only after actual reader and packager success.
    frame_manifest = {
        "schema": request["package_export"]["schema"], "host": host,
        "original_artifact": request["source_artifact"],
        "actual_reader_report": result["actual_reader_report"],
        "files": result["package_inventory"],
        "chunk_characters": request["package_export"]["base64_chunk_characters"]}
    manifest_bytes = encode(frame_manifest)
    print("DF99_PACKAGE_BEGIN " + json.dumps(frame_manifest, sort_keys=True), flush=True)
    for row in result["package_inventory"]:
        data = regular(out / "success-package" / row["path"])
        need(fp(data) == {k: row[k] for k in ("bytes", "sha256", "git_blob")},
             "Package changed before log export")
        encoded = base64.b64encode(data).decode("ascii")
        step = request["package_export"]["base64_chunk_characters"]
        chunks = [encoded[i:i + step] for i in range(0, len(encoded), step)]
        for index, chunk in enumerate(chunks):
            print("DF99_PACKAGE_CHUNK " + json.dumps({
                "path": row["path"], "index": index, "chunks": len(chunks), "data": chunk},
                separators=(",", ":")), flush=True)
    print("DF99_PACKAGE_END " + json.dumps({
        "manifest_sha256": sha(manifest_bytes), "files": len(result["package_inventory"]),
        "total_bytes": sum(row["bytes"] for row in result["package_inventory"]),
        "complete": True}, sort_keys=True), flush=True)
    print(json.dumps({"status": "ORIGINAL_ARTIFACT_AUTHENTICATED_AND_PACKAGED",
                      "report_sha256": result["actual_reader_report"]["sha256"],
                      "new_lean_execution": False}), flush=True)
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
