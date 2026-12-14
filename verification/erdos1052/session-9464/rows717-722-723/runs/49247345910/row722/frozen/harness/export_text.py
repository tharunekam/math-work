#!/usr/bin/env python3
"""Export completed directory evidence as exact indexed base64 log payloads.

Original exporter: session sess-20261214-0559-b74a. Adapted row/session routing only by
sess-20261214-0558-9464. This performs no proof or repository mutation.
Native objects remain in the job artifact and are indexed by their full hashes.
"""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path

PREFIX = "OMA_ARTIFACT_V1 "
CHUNK_BYTES = 16384
MAX_LINE_BYTES = 24 * 1024
MAX_TEXT_BYTES = 32 * 1024 * 1024
MAX_TOTAL_TEXT_BYTES = 128 * 1024 * 1024
NATIVE_SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir",
                   ".o", ".a", ".so", ".dll", ".dylib", ".exe", ".bc")

def payload_meta(kind, path, data):
    assert isinstance(data, bytes)
    return {"kind": kind, "path": path, "bytes": len(data),
            "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + bytes([0]) + data).hexdigest(),
            "chunks": (len(data) + CHUNK_BYTES - 1) // CHUNK_BYTES}

def export_record(record):
    line = PREFIX + json.dumps(record, ensure_ascii=True, separators=(",", ":"))
    if len(line.encode("utf-8")) > MAX_LINE_BYTES:
        raise RuntimeError("Export record exceeds the fixed line limit")
    print(line, flush=True)

def emit_payload(kind, path, data):
    if len(json.dumps(path, ensure_ascii=True)) > 1024:
        raise RuntimeError("Export path exceeds the encoded length limit")
    meta = payload_meta(kind, path, data)
    export_record({"record": "payload", **meta})
    for index in range(meta["chunks"]):
        raw = data[index * CHUNK_BYTES:(index + 1) * CHUNK_BYTES]
        export_record({"record": "chunk", "kind": kind, "path": path,
                       "index": index, "total": meta["chunks"],
                       "data": base64.b64encode(raw).decode("ascii")})
    return meta

def file_meta(path, relative):
    length = path.stat().st_size
    sha256 = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(length).encode("ascii") + bytes([0]))
    count = 0
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            count += len(block)
            sha256.update(block)
            git.update(block)
    if count != length:
        raise RuntimeError("File changed while hashing: " + relative)
    return {"path": relative, "bytes": length, "sha256": sha256.hexdigest(),
            "git_blob": git.hexdigest()}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", required=True, type=Path)
    parser.add_argument("--row", required=True, type=int, choices=[717, 722, 723])
    args = parser.parse_args()
    root = args.root.resolve()
    context = {name: os.environ.get(name) for name in
               ["GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_JOB"]}
    context.update({"session_id": "sess-20261214-0558-9464", "row": args.row,
                    "root": str(args.root), "source_root_exists": root.is_dir(),
                    "archive_available_in_job_artifact": bool(os.environ.get("EVIDENCE_ARTIFACT_ID")),
                    "artifact_id": os.environ.get("EVIDENCE_ARTIFACT_ID"),
                    "artifact_url": os.environ.get("EVIDENCE_ARTIFACT_URL"),
                    "artifact_digest": os.environ.get("EVIDENCE_ARTIFACT_DIGEST"),
                    "pipeline_status": "not_started_or_no_receipt",
                    "export_is_not_a_proof_verdict": True})
    receipt = root / "pipeline-result.json"
    if receipt.is_file() and not receipt.is_symlink():
        result = json.loads(receipt.read_bytes())
        if result.get("packet") != args.row:
            raise RuntimeError("Receipt identifies a different row")
        context["pipeline_status"] = result.get("status", "missing")
    members = []
    total = 0
    if root.is_dir():
        for path in sorted(root.rglob("*")):
            relative = str(path.relative_to(root))
            if path.is_symlink():
                members.append({"path": relative, "kind": "symlink",
                                "target": os.readlink(path), "emitted": False,
                                "reason": "symlink_not_followed"})
                continue
            if not path.is_file():
                continue
            if not path.resolve().is_relative_to(root):
                raise RuntimeError("Evidence file escapes root")
            meta = file_meta(path, relative)
            if path.name.endswith(NATIVE_SUFFIXES):
                members.append({**meta, "emitted": False, "reason": "native_object_in_artifact"})
                continue
            if meta["bytes"] > MAX_TEXT_BYTES or total + meta["bytes"] > MAX_TOTAL_TEXT_BYTES:
                raise RuntimeError("Text export size limit exceeded; complete bytes remain in artifact")
            data = path.read_bytes()
            try:
                data.decode("utf-8")
            except UnicodeDecodeError:
                members.append({**meta, "emitted": False, "reason": "non_utf8_binary_in_artifact"})
                continue
            actual = payload_meta("file", relative, data)
            if any(actual[k] != meta[k] for k in ("bytes", "sha256", "git_blob")):
                raise RuntimeError("Evidence changed before export: " + relative)
            emitted = emit_payload("file", relative, data)
            members.append({**emitted, "emitted": True})
            total += len(data)
    manifest = {"schema_version": 1, "context": context, "members": members,
                "emitted_text_bytes": total,
                "raw_chunk_bytes": CHUNK_BYTES, "max_line_bytes": MAX_LINE_BYTES}
    raw = json.dumps(manifest, sort_keys=True, indent=2).encode("utf-8") + b"\n"
    meta = emit_payload("manifest", "__export_manifest__.json", raw)
    export_record({"record": "complete", "manifest": meta, "context": context})
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
