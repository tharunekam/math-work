#!/usr/bin/env python3
"""Read and export one pinned Actions artifact. This does not run Lean."""
from pathlib import Path, PurePosixPath
from datetime import datetime
import base64
import hashlib
import io
import json
import os
import re
import stat
import sys
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import zipfile

SESSION = "sess-20261214-0559-b74a"
EXPECTED_REQUEST_SHA256 = "b5b385265a4fef1a4cb03f48021502fe83d3db05cea6a2a40f35e0fd42f1f723"
PREFIX = "OMA_ARTIFACT_V1 "
CHUNK_BYTES = 16384
MAX_LINE_BYTES = 24 * 1024
MAX_ARCHIVE_BYTES = 50 * 1024 * 1024
MAX_MEMBER_BYTES = 50 * 1024 * 1024
MAX_TOTAL_UNCOMPRESSED = 100 * 1024 * 1024
MAX_EMITTED_TEXT = 64 * 1024 * 1024
MAX_MEMBERS = 4096
STAGE = "request"
TOKEN = os.environ.get("GH_TOKEN", "")
BINARY_SUFFIXES = (".olean", ".ilean", ".o", ".a", ".so", ".dll", ".exe",
                   ".zip", ".gz", ".zst", ".tar", ".tgz", ".7z",
                   ".png", ".jpg", ".jpeg", ".gif", ".pdf", ".woff", ".woff2")

class ExportError(Exception):
    pass

def require(condition, message):
    if not condition:
        raise ExportError(message)

def payload_meta(kind, path, data):
    require(isinstance(data, bytes), "Payload is not bytes")
    return {
        "kind": kind, "path": path, "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + bytes([0]) + data).hexdigest(),
        "chunks": (len(data) + CHUNK_BYTES - 1) // CHUNK_BYTES,
    }

def export_record(record):
    line = PREFIX + json.dumps(record, ensure_ascii=True, separators=(",", ":"))
    require(len(line.encode("utf-8")) <= MAX_LINE_BYTES, "Export record exceeds fixed line limit")
    print(line, flush=True)

def emit_payload(kind, path, data):
    require(len(json.dumps(path, ensure_ascii=True)) <= 1024, "Export path exceeds encoded length limit")
    meta = payload_meta(kind, path, data)
    export_record({"record": "payload", **meta})
    for index in range(meta["chunks"]):
        raw = data[index * CHUNK_BYTES:(index + 1) * CHUNK_BYTES]
        export_record({
            "record": "chunk", "kind": kind, "path": path,
            "index": index, "total": meta["chunks"],
            "data": base64.b64encode(raw).decode("ascii"),
        })
    return meta

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, file_pointer, code, message, headers, new_url):
        return None

def allowed_download_url(url):
    parsed = urllib.parse.urlsplit(url)
    host = (parsed.hostname or "").lower()
    return (parsed.scheme == "https" and parsed.username is None and parsed.password is None
            and parsed.port in (None, 443) and not parsed.fragment
            and (host == "api.github.com" or host.endswith(".blob.core.windows.net")
                 or host.endswith(".githubusercontent.com") or host.endswith(".amazonaws.com")))

class SafeDownloadRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, file_pointer, code, message, headers, new_url):
        require(allowed_download_url(new_url), "Artifact redirect host or scheme is not allowed")
        require(not any(key.lower() == "authorization" for key in request.headers),
                "Authentication header must not be forwarded to storage")
        return super().redirect_request(request, file_pointer, code, message, headers, new_url)

API = urllib.request.build_opener(NoRedirect)
DOWNLOAD = urllib.request.build_opener(SafeDownloadRedirect)

def read_bounded(response, limit):
    length = response.headers.get("Content-Length")
    if length is not None:
        require(length.isdigit() and int(length) <= limit, "Response exceeds the byte limit")
    chunks = []
    total = 0
    while True:
        chunk = response.read(min(65536, limit - total + 1))
        if not chunk:
            break
        total += len(chunk)
        require(total <= limit, "Response exceeds the byte limit")
        chunks.append(chunk)
    return b"".join(chunks)

def api_request(path):
    require(path.startswith("/repos/tharunekam/math-work/actions/"), "Unexpected API route")
    return urllib.request.Request(
        "https://api.github.com" + path,
        headers={"Authorization": "Bearer " + TOKEN,
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "gpath-artifact-export-" + SESSION},
        method="GET",
    )

def get_json(path):
    with API.open(api_request(path), timeout=60) as response:
        require(response.status == 200, "Unexpected API status")
        data = read_bounded(response, 4 * 1024 * 1024)
    return json.loads(data)

def download_zip(path, limit):
    # The authenticated API call is never followed automatically. The signed
    # storage redirect is requested separately with no authentication header.
    try:
        response = API.open(api_request(path), timeout=60)
    except urllib.error.HTTPError as error:
        require(error.code == 302, "Artifact API did not return the expected redirect")
        location = error.headers.get("Location", "")
        error.close()
        require(allowed_download_url(location), "Artifact storage URL is not allowed")
        request = urllib.request.Request(location,
            headers={"User-Agent": "gpath-artifact-export-" + SESSION}, method="GET")
        with DOWNLOAD.open(request, timeout=60) as response:
            require(response.status == 200, "Artifact storage did not return success")
            return read_bounded(response, limit)
    else:
        with response:
            require(response.status == 200, "Unexpected artifact download status")
            return read_bounded(response, limit)

def parsed_time(value):
    require(isinstance(value, str), "Missing artifact timestamp")
    return datetime.fromisoformat(value.replace("Z", "+00:00"))

def safe_zip_member(info):
    name = info.filename
    require(isinstance(name, str) and name and len(json.dumps(name, ensure_ascii=True)) <= 1024,
            "Invalid ZIP member name length")
    require(not any(ord(c) < 32 or ord(c) == 127 for c in name), "Control character in ZIP path")
    require("\\" not in name and ":" not in name and not name.startswith("/"),
            "Non-POSIX or absolute ZIP path")
    plain = name[:-1] if name.endswith("/") else name
    parts = plain.split("/")
    require(all(part not in ("", ".", "..") for part in parts), "ZIP path traversal or alias")
    require(not PurePosixPath(plain).is_absolute(), "Absolute ZIP path")
    file_type = stat.S_IFMT(info.external_attr >> 16)
    require(file_type in (0, stat.S_IFREG, stat.S_IFDIR), "ZIP symlink or special file rejected")
    require(not (info.flag_bits & 1), "Encrypted ZIP member rejected")
    require(info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
            "Unsupported ZIP compression method")
    require(0 <= info.file_size <= MAX_MEMBER_BYTES, "ZIP member exceeds the byte limit")
    return unicodedata.normalize("NFC", plain)

def main():
    global STAGE
    request_path = Path(__file__).resolve().with_name("request.json")
    request_bytes = request_path.read_bytes()
    require(hashlib.sha256(request_bytes).hexdigest() == EXPECTED_REQUEST_SHA256,
            "Pinned export request checksum mismatch")
    request = json.loads(request_bytes)
    require(request["session_id"] == SESSION and request["schema_version"] == 1, "Export request schema mismatch")
    require(request["repository"] == "tharunekam/math-work", "Export repository mismatch")
    require(request["repository_id"] == 1481102258, "Export repository ID mismatch")
    for key in ("run_id", "run_attempt", "job_id", "artifact_id", "artifact_bytes", "expected_zip_members"):
        require(type(request[key]) is int and request[key] > 0, "Invalid positive ID or byte count")
    require(re.fullmatch("[0-9a-f]{40}", request["head_sha"]) is not None, "Invalid workflow head SHA")
    require(re.fullmatch("[0-9a-f]{64}", request["artifact_sha256"]) is not None, "Invalid artifact SHA256")
    require(request["head_branch"] == "swarm/problem-Erdos128.erdos_128", "Unexpected source branch")
    require(0 < request["max_archive_bytes"] <= MAX_ARCHIVE_BYTES, "Invalid artifact size limit")
    require(request["artifact_bytes"] <= request["max_archive_bytes"], "Expected artifact is too large")
    require(bool(TOKEN), "Ephemeral actions-read token is missing")

    base = "/repos/tharunekam/math-work/actions"
    STAGE = "run-identity"
    run = get_json(base + "/runs/" + str(request["run_id"]) + "/attempts/" + str(request["run_attempt"]))
    require(run["id"] == request["run_id"] and run["run_attempt"] == request["run_attempt"],
            "Run ID or attempt mismatch")
    require(run["repository"]["full_name"] == request["repository"]
            and run["repository"]["id"] == request["repository_id"], "Run repository mismatch")
    require(run["head_sha"] == request["head_sha"] and run["head_branch"] == request["head_branch"],
            "Run head mismatch")
    require(run["event"] == "push" and run["status"] == "completed", "Run is not a completed push")
    require(run["conclusion"] == request["expected_conclusion"], "Run conclusion mismatch")
    STAGE = "job-identity"
    job = get_json(base + "/jobs/" + str(request["job_id"]))
    require(job["id"] == request["job_id"] and job["run_id"] == request["run_id"]
            and job["run_attempt"] == request["run_attempt"], "Job identity mismatch")
    require(job["head_sha"] == request["head_sha"] and job["status"] == "completed"
            and job["conclusion"] == request["expected_conclusion"], "Job state mismatch")
    STAGE = "artifact-identity"
    artifact = get_json(base + "/artifacts/" + str(request["artifact_id"]))
    require(artifact["id"] == request["artifact_id"] and artifact["name"] == request["artifact_name"],
            "Artifact ID or name mismatch")
    require(artifact["size_in_bytes"] == request["artifact_bytes"] and artifact["expired"] is False,
            "Artifact size or expiration mismatch")
    require(artifact["digest"] == "sha256:" + request["artifact_sha256"], "GitHub artifact digest mismatch")
    attached = artifact["workflow_run"]
    require(attached["id"] == request["run_id"] and attached["repository_id"] == request["repository_id"]
            and attached["head_repository_id"] == request["repository_id"], "Artifact run binding mismatch")
    require(attached["head_sha"] == request["head_sha"] and attached["head_branch"] == request["head_branch"],
            "Artifact head binding mismatch")
    require(parsed_time(artifact["created_at"]) >= parsed_time(run["run_started_at"]),
            "Artifact predates the requested run attempt")
    require(artifact["name"].endswith("-" + request["head_sha"] + "-" + str(request["run_attempt"])),
            "Artifact name does not bind the exact head and attempt")

    STAGE = "artifact-download"
    archive = download_zip(base + "/artifacts/" + str(request["artifact_id"]) + "/zip",
                           request["max_archive_bytes"])
    require(len(archive) == request["artifact_bytes"], "Downloaded archive byte count mismatch")
    require(hashlib.sha256(archive).hexdigest() == request["artifact_sha256"],
            "Downloaded archive SHA256 mismatch")
    STAGE = "safe-zip-inspection"
    entries = []
    text_payloads = []
    total_uncompressed = 0
    emitted_text = 0
    seen = set()
    with zipfile.ZipFile(io.BytesIO(archive), "r") as zipped:
        infos = zipped.infolist()
        require(len(infos) == request["expected_zip_members"] and len(infos) <= MAX_MEMBERS,
                "ZIP member count mismatch or excessive count")
        for info in sorted(infos, key=lambda item: item.filename):
            canonical = safe_zip_member(info)
            require(canonical not in seen, "Duplicate or normalized-alias ZIP member")
            seen.add(canonical)
            total_uncompressed += info.file_size
            require(total_uncompressed <= MAX_TOTAL_UNCOMPRESSED, "ZIP expansion exceeds the total limit")
            if info.is_dir():
                entries.append({"path": info.filename, "kind": "directory", "emitted": False, "bytes": 0})
                continue
            data = zipped.read(info)  # zipfile verifies the original member CRC.
            require(len(data) == info.file_size, "ZIP member length mismatch")
            require(TOKEN.encode("utf-8") not in data, "Current authentication token found in artifact")
            meta = payload_meta("member", info.filename, data)
            try:
                data.decode("utf-8", errors="strict")
                is_text = bytes([0]) not in data and not info.filename.lower().endswith(BINARY_SUFFIXES)
            except UnicodeDecodeError:
                is_text = False
            meta["emitted"] = is_text
            meta["content_class"] = "utf8-text" if is_text else "binary-preserved-in-original-zip"
            entries.append(meta)
            if is_text:
                emitted_text += len(data)
                require(emitted_text <= MAX_EMITTED_TEXT, "Text export exceeds the aggregate byte limit")
                text_payloads.append((info.filename, data))
    context = {key: request[key] for key in ("session_id", "repository", "repository_id", "run_id",
               "run_attempt", "head_sha", "head_branch", "expected_conclusion", "job_id",
               "artifact_id", "artifact_name", "artifact_sha256", "artifact_bytes")}
    STAGE = "indexed-log-export"
    export_record({"record": "begin", "format_version": 1, "context": context,
                   "request_sha256": EXPECTED_REQUEST_SHA256, "chunk_bytes": CHUNK_BYTES,
                   "zip_members": len(entries), "proof_acceptance_inferred": False})
    archive_meta = emit_payload("archive", "artifact.zip", archive)
    emitted = [archive_meta]
    for name, data in text_payloads:
        emitted.append(emit_payload("member", name, data))
    manifest = {
        "format_version": 1, "context": context, "request_sha256": EXPECTED_REQUEST_SHA256,
        "exporter_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "archive": archive_meta, "members": entries, "emitted_payloads": emitted,
        "total_uncompressed_bytes": total_uncompressed, "emitted_text_bytes": emitted_text,
        "proof_acceptance_inferred": False,
        "note": "Original ZIP is retained verbatim; binary/native objects are not separately printed.",
    }
    manifest_bytes = json.dumps(manifest, sort_keys=True, indent=2).encode("utf-8") + b"\n"
    manifest_meta = emit_payload("manifest", "__export_manifest__.json", manifest_bytes)
    export_record({"record": "complete", "context": context, "manifest": manifest_meta,
                   "payload_count": len(emitted), "zip_member_count": len(entries),
                   "export_only_no_lean_execution": True})

if __name__ == "__main__":
    try:
        main()
    except BaseException as error:
        # Never print exception URLs, response bodies, request headers, or tokens.
        failure = {"record": "error", "stage": STAGE, "error_type": type(error).__name__}
        if isinstance(error, ExportError):
            failure["reason"] = str(error)
        elif isinstance(error, urllib.error.HTTPError):
            failure["http_status"] = error.code
        export_record(failure)
        sys.exit(1)
