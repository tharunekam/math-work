#!/usr/bin/env python3
"""Export original verified endpoint bytes; no Lean or collector rerun.

Session: sess-20261214-0559-qx4d. Inert until reviewed workflow activation.
"""
from pathlib import Path, PurePosixPath
import argparse
import base64
import hashlib
import io
import json
import os
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPO = "tharunekam/math-work"
API = "https://api.github.com/repos/" + REPO + "/"
RUN, JOB, ATTEMPT = 49232159559, 151458371511, 1
ACTIVATION = "a4b23250161b3670a4fdc13e7ebd87cc524a120a"
ARTIFACT, ZIP_BYTES = 16725657598, 3270999
ZIP_SHA = "e6693de05c406daf2e019e2ae1f247adee6277e819f89a3faf4aea3c3c498093"
COLLECTION_SHA = "1a7f1073070b368bbad39e1eda3a24c6c341b469e35ae943c8a4cf82f81120a5"
RECONCILIATION_SHA = "f06027d9417ee28675044af48d209ace6a139ddfd32e8798700842ae19a074b2"
LANES = {
    "UnitaryEndpointExclusions": (16724278321, 1274523,
        "5fda79e7f4eaf901eb15c9f10e508979830452a34a54ea5b27460b1752c3bfab"),
    "UnitaryNextSeedBounds": (16725245271, 1273145,
        "95f0766947f17dce3c0ace5b3bcd9d864b60cb2a0b47cf3387fb475ea830c3a4"),
}


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def binding(raw):
    return {"bytes": len(raw), "sha256": sha(raw)}


def indexed(items):
    result = {}
    for item in items:
        path = item["path"]
        need(path not in result, "Duplicate manifest path")
        result[path] = item
    return result


def safe_name(name):
    path = PurePosixPath(name)
    need(name and not path.is_absolute() and ".." not in path.parts and "\\" not in name,
         "Unsafe archive or output path")


class SafeRedirects(urllib.request.HTTPRedirectHandler):
    def __init__(self):
        super().__init__()
        self.hosts = []

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        target = urllib.parse.urlsplit(newurl)
        host = target.hostname or ""
        need(target.scheme == "https" and target.username is None and target.password is None,
             "Unsafe download redirect")
        need(host == "api.github.com" or host.endswith(".blob.core.windows.net") or
             host.endswith(".githubusercontent.com") or host.endswith(".s3.amazonaws.com"),
             "Unexpected GitHub download host")
        self.hosts.append(host)
        forwarded = dict(req.headers) if host == "api.github.com" else {
            "User-Agent": "e1052-qx4d-byte-export", "Accept": "application/octet-stream"}
        return urllib.request.Request(newurl, headers=forwarded, method="GET")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results", required=True, type=Path)
    args = parser.parse_args()
    root = args.results.resolve()
    need(not root.exists() or not any(root.iterdir()), "Use a fresh empty output directory")
    root.mkdir(parents=True, exist_ok=True)
    provenance = {"schema": "e1052-qx4d-byte-export-provenance-v1", "success": False,
        "session": "sess-20261214-0559-qx4d", "lean_rerun": False, "collector_rerun": False,
        "official_stock_verdict": None, "errors": [], "retrievals": [],
        "execution": {k: os.environ.get(k) for k in
                      ["GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"]}}
    token = os.environ.get("GITHUB_TOKEN", "")
    redirects = SafeRedirects()
    opener = urllib.request.build_opener(redirects)

    def get(relative, save_as=None):
        url = API + relative
        for attempt in range(1, 5):
            redirects.hosts = []
            record = {"url": url, "attempt": attempt}
            provenance["retrievals"].append(record)
            delay = min(2 ** attempt, 16)
            try:
                request = urllib.request.Request(url, method="GET", headers={
                    "Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                    "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "e1052-qx4d-byte-export"})
                with opener.open(request, timeout=60) as response:
                    need(response.status == 200, "Unexpected response status")
                    raw = response.read()
                    record["status"] = response.status
                    record["headers"] = {key: response.headers[key] for key in
                        ["Date", "ETag", "X-GitHub-Request-Id", "Content-Type", "Content-Length"]
                        if key in response.headers}
                record.update(binding(raw))
                record["redirect_hosts"] = list(redirects.hosts)
                if save_as is not None:
                    (root / save_as).write_bytes(raw)
                    record["saved_as"] = save_as
                return raw
            except urllib.error.HTTPError as error:
                record["status"] = error.code
                retry = error.code in {408, 429, 500, 502, 503, 504} or (
                    error.code == 403 and error.headers.get("X-RateLimit-Remaining") == "0")
                wait, reset = error.headers.get("Retry-After"), error.headers.get("X-RateLimit-Reset")
                try:
                    if wait is not None:
                        delay = max(delay, float(wait))
                    elif error.code == 403 and reset is not None:
                        delay = max(delay, float(reset) - time.time() + 1)
                except ValueError:
                    retry = False
                record["retry_delay_seconds"] = delay
                error.close()
                need(retry and attempt < 4 and 0 <= delay <= 60, "GET failed: HTTP " + str(error.code))
            except (urllib.error.URLError, TimeoutError, ConnectionError) as error:
                record["error"] = type(error).__name__
                need(attempt < 4, "GET transport retries exhausted")
            record["redirect_hosts"] = list(redirects.hosts)
            time.sleep(delay)
        raise ValueError("GET retries exhausted")

    try:
        need(token and os.environ.get("GITHUB_REPOSITORY") == REPO, "Wrong repository or missing token")
        artifact = json.loads(get("actions/artifacts/" + str(ARTIFACT), "artifact.json"))
        need(artifact["id"] == ARTIFACT and artifact["size_in_bytes"] == ZIP_BYTES and
             artifact["digest"] == "sha256:" + ZIP_SHA and artifact["expired"] is False and
             artifact["name"] == f"e1052-endpoints-qx4d-collected-{RUN}-{ATTEMPT}" and
             artifact["workflow_run"]["id"] == RUN and artifact["workflow_run"]["head_sha"] == ACTIVATION,
             "Collection artifact metadata mismatch")
        job = json.loads(get("actions/jobs/" + str(JOB), "job.json"))
        need(job["id"] == JOB and job["run_id"] == RUN and job["run_attempt"] == ATTEMPT and
             job["head_sha"] == ACTIVATION and job["name"] == "collect" and
             job["status"] == "completed" and job["conclusion"] == "success", "Collection job mismatch")
        raw_zip = get("actions/artifacts/" + str(ARTIFACT) + "/zip")
        need(binding(raw_zip) == {"bytes": ZIP_BYTES, "sha256": ZIP_SHA}, "Collection ZIP digest mismatch")
        exported = []
        with zipfile.ZipFile(io.BytesIO(raw_zip)) as outer:
            names = outer.namelist()
            need(len(names) == len(set(names)) == 21, "Collection ZIP member inventory mismatch")
            for name in names:
                safe_name(name)
            collection_raw = outer.read("collection.json")
            need(binding(collection_raw) == {"bytes": 13294, "sha256": COLLECTION_SHA},
                 "Collection receipt differs from independently observed job-log bytes")
            collection = json.loads(collection_raw)
            need(collection["success"] is True and collection["errors"] == [] and
                 collection["source_run_id"] == 49226307819 and collection["source_run_attempt"] == 1 and
                 collection["execution"] == {"repository": REPO, "commit": ACTIVATION,
                     "run_id": str(RUN), "run_attempt": str(ATTEMPT)} and
                 collection["command"]["exit_code"] == 0 and collection["command"]["timed_out"] is False,
                 "Collection did not finish actual authentication")
            entries = indexed(collection["files"])
            need(set(entries) | {"collection.json"} == set(names) and len(entries) == 20,
                 "Collection receipt omits or duplicates a ZIP member")
            for name, entry in entries.items():
                need(binding(outer.read(name)) == {"bytes": entry["bytes"], "sha256": entry["sha256"]},
                     "Actual collection member digest mismatch: " + name)
            reconciliation_raw = outer.read("reconciled/reconciliation.json")
            need(binding(reconciliation_raw) == {"bytes": 4414, "sha256": RECONCILIATION_SHA},
                 "Reconciliation report identity mismatch")
            report = json.loads(reconciliation_raw)
            need(report["success"] is True and report["status"] == "PASSED_FULL_RECONCILIATION" and
                 report["full_artifact_authentication"] is True and report["errors"] == [],
                 "Existing full reconciliation was not successful")

            def emit_file(path, raw, source_zip, member):
                safe_name(path)
                exported.append({"path": path, "source_zip": source_zip, "source_member": member,
                                 **binding(raw), "encoding": "base64", "data": base64.b64encode(raw).decode("ascii")})

            for module, (artifact_id, zip_bytes, zip_sha) in LANES.items():
                inner_raw = outer.read(module + ".zip")
                need(binding(inner_raw) == {"bytes": zip_bytes, "sha256": zip_sha}, "Original ZIP digest mismatch")
                lane = report["lanes"][module]
                need(lane["success"] is True and lane["artifact_bytes_verified"] is True and
                     lane["artifact"]["id"] == artifact_id, "Original lane did not pass byte authentication")
                report_name = "reconciled/" + module + ".artifact-verification.json"
                verification_raw = outer.read(report_name)
                need(sha(verification_raw) == lane["artifact_verification_sha256"], "Verification report mismatch")
                verification = json.loads(verification_raw)
                need(verification["zip_sha256"] == zip_sha and verification["zip_bytes"] == zip_bytes and
                     verification["zip_member_count"] == 84 and verification["command_streams_rehashed"] == 52 and
                     verification["native_objects_rehashed"] == 54, "Wrong actual verification scope")
                zip_manifest = indexed(verification["zip_members"])
                with zipfile.ZipFile(io.BytesIO(inner_raw)) as inner:
                    need(len(inner.namelist()) == len(set(inner.namelist())) == 84 and
                         set(inner.namelist()) == set(zip_manifest), "Original ZIP member inventory mismatch")
                    receipt_raw = inner.read("receipt.json")
                    need(receipt_raw == outer.read("reconciled/" + module + ".receipt.json"),
                         "Original receipt differs from collected receipt")
                    receipt = json.loads(receipt_raw)
                    need(receipt["module"] == module and receipt["success"] is True and receipt["status"] == "passed" and
                         len(receipt["commands"]) == 26 and receipt["errors"] == [], "Original receipt incomplete")
                    need(indexed(verification["native_objects"]) == indexed(receipt["objects"]) and
                         len(verification["native_objects"]) == 54, "Actual native manifest/receipt mismatch")
                    expected_streams = {c["label"] + suffix for c in receipt["commands"]
                                        for suffix in [".stdout", ".stderr"]}
                    need(len(expected_streams) == 52 and expected_streams ==
                         {name for name in inner.namelist() if name.endswith((".stdout", ".stderr"))},
                         "Missing or extra original command streams")
                    for command in receipt["commands"]:
                        need(command["exit_code"] == 0 and command["timed_out"] is False, "Failed original command")
                        for suffix in [".stdout", ".stderr"]:
                            name = command["label"] + suffix
                            raw = inner.read(name)
                            expected = zip_manifest[name]
                            need(sha(raw) == command[suffix[1:] + "_sha256"] and
                                 binding(raw) == {"bytes": expected["bytes"], "sha256": expected["sha256"]},
                                 "Original raw command stream digest mismatch: " + name)
                            emit_file(module + "/commands/" + name, raw, module + ".zip", name)
                emit_file(module + "/artifact-verification.json", verification_raw, "collection.zip", report_name)
        need(len(exported) == len({x["path"] for x in exported}) == 106, "Export file count mismatch")
        payload = {"schema": "e1052-qx4d-verified-stream-export-v1", "session": "sess-20261214-0559-qx4d",
            "source_collection_run": RUN, "source_collection_job": JOB, "source_collection_activation": ACTIVATION,
            "source_collection_artifact": ARTIFACT, "source_collection_zip": {"bytes": ZIP_BYTES, "sha256": ZIP_SHA},
            "source_collection_receipt": {"bytes": 13294, "sha256": COLLECTION_SHA},
            "source_reconciliation": {"bytes": 4414, "sha256": RECONCILIATION_SHA},
            "success": True, "lean_rerun": False, "collector_rerun": False,
            "native_binaries_exported": False, "official_stock_verdict": None, "files": exported}
        payload_raw = (json.dumps(payload, indent=2) + "\n").encode()
        (root / "export.json").write_bytes(payload_raw)
        provenance.update({"success": True, "export": binding(payload_raw), "file_count": 106})
        print("QX4D_STREAM_EXPORT_BINDING " + json.dumps({**binding(payload_raw), "file_count": 106}), flush=True)
        print("QX4D_STREAM_EXPORT_JSON_BEGIN", flush=True)
        sys.stdout.buffer.write(payload_raw)
        sys.stdout.buffer.flush()
        print("QX4D_STREAM_EXPORT_JSON_END", flush=True)
    except Exception as error:
        provenance["errors"].append({"type": type(error).__name__,
            "message": str(error) if isinstance(error, ValueError) else type(error).__name__})
    finally:
        raw = (json.dumps(provenance, indent=2) + "\n").encode()
        (root / "provenance.json").write_bytes(raw)
        print("QX4D_STREAM_EXPORT_RESULT " + json.dumps({"success": provenance["success"],
              "provenance": binding(raw), "errors": provenance["errors"]}), flush=True)
    return 0 if provenance["success"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
