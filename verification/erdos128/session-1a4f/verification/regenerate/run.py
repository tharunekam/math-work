#!/usr/bin/env python3
"""Recover the frozen D0 numerical source, audit it, and create Git blobs only.

This runner never updates a Git branch/ref and never claims Lean acceptance.
Session sess-20261214-0603-1a4f. Standard-library Python only.
"""
from __future__ import annotations

import argparse
import base64
from datetime import datetime, timezone
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time
import urllib.error
import urllib.request
import zlib

SESSION = "sess-20261214-0603-1a4f"
REPOSITORY = "tharunekam/math-work"
SOURCE_COMMIT = "b4c6858912d6acb5a76b10eb8bf22b7b0e65aa8c"
PREFIX = "verification/erdos128/session-1a4f"
EMIT = PREFIX + "/emit"
CHECKPOINT = PREFIX + "/recovery/source-checkpoint.json"
CHECKPOINT_BLOB = "b9898da803c1126a69d4442c69e17ffe607dc242"
PACKET_GZIP = PREFIX + "/search/refined.json.gz"
PACKET = PREFIX + "/search/refined.json"
PACKET_SHA256 = "ed9dc7db9b51b3606e264586256c94ea2a9a6d721ee5a0d4a523e2f5467c4a58"
PACKET_BYTES = 7365135
MANIFEST = EMIT + "/full/numeric-manifest.json"
MANIFEST_BLOB = "9f89caf8d6991c6a64a7d37d17f39ee7aa3b89f3"
MANIFEST_SHA256 = "320b5cb9570147ec49e83db4ae774c3f61042675df0d1856a72a0e082eabd581"
INTEGER_STREAM = EMIT + "/full/integer-leaves.jsonl.gz"
RUNNER_PATH = PREFIX + "/verification/regenerate/run.py"
SELECTOR_PATH = PREFIX + "/verification/regenerate/active.json"
SCRIPTS = {
    "compact14.py": "abf597d066e38fcd9e6199c9243cbeffecea03ad",
    "full.py": "af2b2d29b83d0545e896ef2648e8d2a9101d31d9",
    "mirror.py": "c2cb44e9c8d6198a334dc43fd760430bd86bcedb",
    "full_mirror.py": "e841906e084ae9f940279eaad987822f643feeb2",
    "source_audit.py": "11e2f97d8a02a270219c7be037774fc5c6556519",
}
LEAN_PATHS = ["lemmas/E128Session1a4f/Numeric/Common.lean"] + [
    "lemmas/E128Session1a4f/Numeric/Shard%03d.lean" % n for n in range(33)
] + ["lemmas/E128Session1a4f/Numeric/Full.lean"]
JSON_PAYLOADS = [
    MANIFEST, EMIT + "/numeric-manifest.json",
    EMIT + "/full/leaf-map.json", EMIT + "/full/shards.json",
]
API_URL = "https://api.github.com/repos/" + REPOSITORY + "/git/blobs"


def utc():
    return datetime.now(timezone.utc).isoformat()


def bind_bytes(raw):
    return dict(bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest(),
                git_blob=hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest())


def binding(path):
    return bind_bytes(Path(path).read_bytes())


def json_write(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def checked_path(root, relative):
    if not isinstance(relative, str):
        raise ValueError("Path must be a string")
    part = Path(relative)
    if part.is_absolute() or ".." in part.parts:
        raise ValueError("Escaping path")
    path = root / part
    if path.is_symlink() or not path.is_file() or not path.resolve().is_relative_to(root):
        raise ValueError("Missing, escaping, or symbolic-link file: " + relative)
    return path


def require_original(path, expected):
    actual = binding(path)
    if actual["git_blob"] != expected["sha"] or actual["bytes"] != expected["bytes"]:
        raise ValueError("Original checkpoint mismatch: " + str(path))
    return actual


class Recorder:
    def __init__(self, root, child_env):
        self.root = root
        self.env = child_env
        self.commands = []

    def run(self, label, argv, cwd, timeout):
        if not re.fullmatch(r"[A-Za-z0-9_.-]+", label):
            raise ValueError("Invalid command label")
        index = len(self.commands)
        stem = "%03d-%s" % (index, label)
        stdout = self.root / (stem + ".stdout")
        stderr = self.root / (stem + ".stderr")
        command = [str(x) for x in argv]
        row = dict(label=label, command=command, cwd=str(cwd),
                   started_at_utc=utc(), timeout_seconds=timeout, status="running")
        self.commands.append(row)
        json_write(self.root / "commands.json", self.commands)
        print("COMMAND " + json.dumps(dict(label=label, status="started")), flush=True)
        began = time.monotonic()
        proc = None
        try:
            with stdout.open("wb") as out, stderr.open("wb") as err:
                proc = subprocess.Popen(command, cwd=cwd, env=self.env,
                                        stdout=out, stderr=err, start_new_session=True)
                row["pid"] = proc.pid
                json_write(self.root / "commands.json", self.commands)
                try:
                    proc.wait(timeout=timeout)
                except subprocess.TimeoutExpired:
                    row["timed_out"] = True
                    os.killpg(proc.pid, signal.SIGTERM)
                    try:
                        proc.wait(timeout=10)
                    except subprocess.TimeoutExpired:
                        os.killpg(proc.pid, signal.SIGKILL)
                        proc.wait()
        except BaseException:
            if proc is not None and proc.poll() is None:
                os.killpg(proc.pid, signal.SIGTERM)
                try:
                    proc.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    os.killpg(proc.pid, signal.SIGKILL)
                    proc.wait()
            raise
        finally:
            row.update(ended_at_utc=utc(), seconds=round(time.monotonic() - began, 6),
                       exit_code=None if proc is None else proc.returncode)
            row["status"] = "passed" if row["exit_code"] == 0 and not row.get("timed_out") else "failed"
            for key, path in [("stdout", stdout), ("stderr", stderr)]:
                if path.exists():
                    row[key] = dict(path=path.name, **binding(path))
            json_write(self.root / "commands.json", self.commands)
            print("COMMAND " + json.dumps(dict(label=label, status=row["status"],
                  exit_code=row["exit_code"], seconds=row["seconds"])), flush=True)
        if row["status"] != "passed":
            raise RuntimeError("Command failed: " + label)
        return stdout.read_bytes(), stderr.read_bytes()

    def git_text(self, label, cwd, *args):
        stdout, stderr = self.run(label, ["git", *args], cwd, 60)
        if stderr:
            raise RuntimeError("Unexpected Git diagnostic: " + label)
        return stdout.decode("utf-8").strip()


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def create_blob(raw, token, path, records, output):
    expected = bind_bytes(raw)
    body = json.dumps(dict(content=base64.b64encode(raw).decode("ascii"),
                           encoding="base64"), separators=(",", ":")).encode()
    opener = urllib.request.build_opener(NoRedirect())
    for attempt in range(1, 4):
        record = dict(path=path, method="POST", endpoint=API_URL, attempt=attempt,
                      input=expected, started_at_utc=utc())
        records.append(record)
        json_write(output / "api-requests.json", records)
        request = urllib.request.Request(API_URL, data=body, method="POST", headers={
            "Accept": "application/vnd.github+json",
            "Authorization": "Bearer " + token,
            "Content-Type": "application/json",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "e128-session-1a4f-regeneration",
        })
        retry = False
        try:
            with opener.open(request, timeout=60) as response:
                response_raw = response.read(65537)
                if len(response_raw) > 65536:
                    raise RuntimeError("Oversized Git blob response")
                record["status_code"] = response.status
                parsed = json.loads(response_raw)
            if record["status_code"] not in (200, 201):
                raise RuntimeError("Unexpected Git blob response status")
            if parsed.get("sha") != expected["git_blob"]:
                raise RuntimeError("GitHub returned a different blob SHA")
            record["response"] = parsed
            record["status"] = "passed"
            return dict(path=path, sha=expected["git_blob"],
                        sha256=expected["sha256"], bytes=expected["bytes"])
        except urllib.error.HTTPError as exc:
            record.update(status="failed", status_code=exc.code,
                          error="HTTPError")
            retry = exc.code in (429, 500, 502, 503, 504)
            if not retry:
                raise RuntimeError("Git blob API returned HTTP %s" % exc.code) from None
        except (urllib.error.URLError, TimeoutError) as exc:
            record.update(status="failed", error=type(exc).__name__)
            retry = True
        finally:
            record["ended_at_utc"] = utc()
            json_write(output / "api-requests.json", records)
        if not retry or attempt == 3:
            raise RuntimeError("Git blob upload exhausted retries for " + path)
        time.sleep(min(2 ** attempt, 8))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--control-root", type=Path, required=True)
    parser.add_argument("--source-root", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    control = args.control_root.resolve()
    source = args.source_root.resolve()
    output = args.output.resolve()
    if output.exists():
        raise ValueError("Evidence output must not already exist")
    output.mkdir(parents=True)
    token = os.environ.get("GITHUB_TOKEN", "")
    env = dict(os.environ)
    for key in ["GITHUB_TOKEN", "GH_TOKEN", "PYTHONPATH", "PYTHONHOME", "PYTHONSAFEPATH", "PYTHONOPTIMIZE"]:
        env.pop(key, None)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    recorder = Recorder(output, env)
    verdict = dict(session_id=SESSION, status="running", started_at_utc=utc(),
                   source_commit=SOURCE_COMMIT, repository=REPOSITORY,
                   scope="Exact source regeneration and independent arithmetic audits only",
                   lean_verdict=None, original_donor_verdict=None,
                   registered_stock_verdict=None, ref_mutation_performed=False)
    uploads = []
    api_records = []
    verified_inputs = {}
    try:
        if sys.flags.optimize != 0:
            raise ValueError("Optimized Python would disable assertion-based audit gates")
        if os.environ.get("GITHUB_REPOSITORY") != REPOSITORY:
            raise ValueError("Unexpected Actions repository")
        if os.environ.get("GITHUB_EVENT_NAME") != "push":
            raise ValueError("Expected the narrow push activation")
        if os.environ.get("GITHUB_REF") != "refs/heads/swarm/problem-Erdos128.erdos_128":
            raise ValueError("Unexpected activation branch")
        if not token:
            raise ValueError("The GitHub-provided GITHUB_TOKEN is required for blob uploads")
        control_commit = recorder.git_text("control-commit", control, "rev-parse", "HEAD")
        if control_commit != os.environ.get("GITHUB_SHA"):
            raise ValueError("Control checkout is not the triggering commit")
        if recorder.git_text("source-commit", source, "rev-parse", "HEAD") != SOURCE_COMMIT:
            raise ValueError("Source checkout is not the frozen commit")
        selector_path = checked_path(control, SELECTOR_PATH)
        selector_raw = selector_path.read_bytes()
        selector = json.loads(selector_raw)
        if selector.get("enabled") is not True or selector.get("upload_blobs") is not True:
            raise ValueError("Selector is not enabled for verified blob recovery")
        if selector.get("schema_version") != 1 or selector.get("session_id") != SESSION:
            raise ValueError("Wrong selector schema/session")
        if selector.get("source_commit") != SOURCE_COMMIT or selector.get("checkpoint_git_blob") != CHECKPOINT_BLOB:
            raise ValueError("Selector changed the frozen source/checkpoint")
        own_file = Path(__file__).resolve()
        if own_file != checked_path(control, RUNNER_PATH).resolve():
            raise ValueError("Runner is outside the reviewed control path")
        runner_binding = binding(own_file)
        if selector.get("runner_git_blob") != runner_binding["git_blob"]:
            raise ValueError("Runner differs from the reviewed selector")
        (output / "executed-run.py").write_bytes(own_file.read_bytes())
        (output / "active.json").write_bytes(selector_raw)
        verdict.update(control_commit=control_commit, runner=runner_binding,
                       selector=bind_bytes(selector_raw),
                       run_id=os.environ.get("GITHUB_RUN_ID"),
                       run_attempt=os.environ.get("GITHUB_RUN_ATTEMPT"),
                       python=sys.version, zlib_compile=zlib.ZLIB_VERSION,
                       zlib_runtime=getattr(zlib, "ZLIB_RUNTIME_VERSION", None))
        checkpoint_path = checked_path(source, CHECKPOINT)
        checkpoint_raw = checkpoint_path.read_bytes()
        if bind_bytes(checkpoint_raw)["git_blob"] != CHECKPOINT_BLOB:
            raise ValueError("Recovery checkpoint changed")
        checkpoint = json.loads(checkpoint_raw)
        entries = checkpoint["all_original_files"]
        if len(entries) != 139 or checkpoint["session_id"] != SESSION:
            raise ValueError("Wrong original checkpoint inventory")
        original = {}
        for entry in entries:
            path, sha, size = entry["path"], entry["sha"], entry["bytes"]
            if path in original or Path(path).is_absolute() or ".." in Path(path).parts:
                raise ValueError("Invalid/duplicate checkpoint path")
            if not re.fullmatch(r"[0-9a-f]{40}", sha) or type(size) is not int or size < 0:
                raise ValueError("Invalid checkpoint binding")
            original[path] = entry
        if checkpoint.get("rational_packet_sha256") != PACKET_SHA256:
            raise ValueError("Checkpoint packet identity changed")
        (output / "source-checkpoint.json").write_bytes(checkpoint_raw)
        for name, sha in SCRIPTS.items():
            path = EMIT + "/" + name
            item = require_original(checked_path(source, path), original[path])
            if item["git_blob"] != sha:
                raise ValueError("Recovered script is not the exact reviewed original")
        inputs = [EMIT + "/" + n for n in SCRIPTS] + [
            PREFIX + "/inputs/verify.py", CHECKPOINT, PACKET_GZIP,
        ]
        for index, relative in enumerate(inputs):
            path = checked_path(source, relative)
            item = binding(path)
            head_blob = recorder.git_text("input-blob-%02d" % index, source,
                                          "rev-parse", "HEAD:" + relative)
            if head_blob != item["git_blob"]:
                raise ValueError("Tracked input changed: " + relative)
            verified_inputs[relative] = item
            target = output / "frozen-inputs" / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)
        json_write(output / "input-bindings.json", verified_inputs)
        began = time.monotonic()
        with gzip.open(checked_path(source, PACKET_GZIP), "rb") as compressed:
            packet_raw = compressed.read(PACKET_BYTES + 1)
        if len(packet_raw) != PACKET_BYTES or hashlib.sha256(packet_raw).hexdigest() != PACKET_SHA256:
            raise ValueError("Decompressed packet is not the authenticated certificate")
        (source / PACKET).write_bytes(packet_raw)
        verdict["packet"] = dict(**bind_bytes(packet_raw),
                                decompression_seconds=round(time.monotonic() - began, 6))
        recorder.run("generate-complete-source", [
            sys.executable, "-B", source / EMIT / "full.py",
            "--packet", source / PACKET, "--expected-sha256", PACKET_SHA256,
            "--max-leaves", "96",
        ], source, 180)
        manifest_raw = checked_path(source, MANIFEST).read_bytes()
        manifest_binding = bind_bytes(manifest_raw)
        if manifest_binding["git_blob"] != MANIFEST_BLOB or manifest_binding["sha256"] != MANIFEST_SHA256:
            raise ValueError("Regenerated full manifest differs from the original")
        manifest = json.loads(manifest_raw)
        manifest_paths = [m["source"] for m in manifest["modules"]]
        if manifest_paths != LEAN_PATHS or len(set(manifest_paths)) != 35:
            raise ValueError("Wrong generated Lean module inventory/order")
        verified_payloads = {}
        for relative in LEAN_PATHS + JSON_PAYLOADS:
            verified_payloads[relative] = require_original(checked_path(source, relative), original[relative])
        for entry in manifest["modules"]:
            if entry["sha256"] != verified_payloads[entry["source"]]["sha256"]:
                raise ValueError("Manifest SHA256 differs from generated source")
        if manifest["statistics"] != dict(leaves=1529, splits=1528, products=114459,
                halves=17476, max_depth=32, max_denominator_digits=344, max_row_scale=988347):
            raise ValueError("Changed complete candidate statistics")
        integer_binding = binding(checked_path(source, INTEGER_STREAM))
        integer_original = original[INTEGER_STREAM]
        integer_identical = (integer_binding["git_blob"] == integer_original["sha"] and
                             integer_binding["bytes"] == integer_original["bytes"])
        verdict["integer_container"] = dict(actual=integer_binding, original=integer_original,
                                             reproduced_byte_for_byte=integer_identical)
        json_write(output / "generated-bindings.json", verified_payloads)
        recorder.run("independent-source-audit", [
            sys.executable, "-B", source / EMIT / "source_audit.py",
            "--manifest", source / MANIFEST, "--integers", source / INTEGER_STREAM,
            "--output", output / "source-audit.json",
        ], source, 180)
        source_audit = json.loads((output / "source-audit.json").read_bytes())
        expected_audit = dict(status="passed", manifest_sha256=MANIFEST_SHA256,
            packet_sha256=PACKET_SHA256, integer_stream_sha256=integer_binding["sha256"],
            audit_source_sha256=verified_inputs[EMIT + "/source_audit.py"]["sha256"],
            modules=35, graph_entries=196, base_rows=22, leaves=1529,
            splits=1528, products=114459, halves=17476)
        if any(source_audit.get(k) != v for k, v in expected_audit.items()):
            raise ValueError("Independent source audit did not cover the frozen complete candidate")
        verdict["source_projection_verdict"] = "passed"
        json_write(output / "progress.json", verdict)
        recorder.run("independent-complete-integer-mirror", [
            sys.executable, "-B", source / EMIT / "full_mirror.py",
            "--packet", source / PACKET, "--expected-sha256", PACKET_SHA256,
            "--integers", source / INTEGER_STREAM, "--output", output / "integer-audit",
        ], source, 1200)
        mirror = json.loads((output / "integer-audit/verdict.json").read_bytes())
        expected_mirror = dict(status="passed", source_packet_sha256=PACKET_SHA256,
            integer_stream_sha256=integer_binding["sha256"],
            full_mirror_sha256=verified_inputs[EMIT + "/full_mirror.py"]["sha256"],
            leaf_mirror_sha256=verified_inputs[EMIT + "/mirror.py"]["sha256"],
            leaves=1529, splits=1528, matrix_entries=299684,
            source_products=114459, source_halves=17476,
            max_leaf_denominator_digits=344, largest_row_scale=988347)
        if any(mirror.get(k) != v for k, v in expected_mirror.items()):
            raise ValueError("Full integer mirror did not accept every original leaf")
        verdict["arithmetic_verdict"] = "passed"
        # Different zlib versions can encode an identical stream differently.
        # Keep such a container in the artifact, but upload it as an original
        # checkpoint payload only when its entire Git object also matches.
        if integer_identical:
            verified_payloads[INTEGER_STREAM] = integer_binding
        else:
            verdict["not_uploaded_container"] = INTEGER_STREAM
        snapshots = dict(verified_payloads)
        snapshots[INTEGER_STREAM] = integer_binding
        snapshots[PACKET] = bind_bytes(packet_raw)
        for relative, expected in {**verified_inputs, **snapshots}.items():
            if binding(checked_path(source, relative)) != expected:
                raise ValueError("Input/output changed after its audit: " + relative)
        for relative in snapshots:
            target = output / "generated" / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(checked_path(source, relative), target)
        json_write(output / "verified-upload-plan.json", [
            dict(path=path, sha=value["git_blob"], sha256=value["sha256"], bytes=value["bytes"])
            for path, value in verified_payloads.items()
        ])
        for relative, expected in verified_payloads.items():
            raw = checked_path(source, relative).read_bytes()
            if bind_bytes(raw) != expected:
                raise ValueError("Payload changed before upload")
            item = create_blob(raw, token, relative, api_records, output)
            uploads.append(item)
            json_write(output / "uploaded-blobs.json", uploads)
            print("BLOB " + json.dumps(item, separators=(",", ":")), flush=True)
        for relative, expected in {**verified_inputs, **snapshots}.items():
            if binding(checked_path(source, relative)) != expected:
                raise ValueError("Input/output changed during uploads: " + relative)
        if recorder.git_text("final-source-commit", source, "rev-parse", "HEAD") != SOURCE_COMMIT:
            raise ValueError("Source commit moved")
        if recorder.git_text("final-control-commit", control, "rev-parse", "HEAD") != control_commit:
            raise ValueError("Control commit moved")
        verdict.update(status="REGENERATED_AUDITED_BLOBS_UPLOADED",
                       generated_lean_modules=35, original_inventory_files=139,
                       uploaded_blobs=len(uploads), manifest=manifest_binding,
                       source_audit=binding(output / "source-audit.json"),
                       integer_audit=binding(output / "integer-audit/verdict.json"))
    except BaseException as exc:
        message = str(exc)
        if token:
            message = message.replace(token, "[REDACTED]")
        verdict.update(status="failed", error=type(exc).__name__ + ": " + message)
    finally:
        verdict["ended_at_utc"] = utc()
        json_write(output / "verdict.json", verdict)
        json_write(output / "uploaded-blobs.json", uploads)
        index = []
        for path in sorted(output.rglob("*")):
            if path.is_file() and path.name != "SHA256SUMS":
                index.append(binding(path)["sha256"] + "  " + path.relative_to(output).as_posix())
        (output / "SHA256SUMS").write_text("\n".join(index) + "\n")
        print("BLOB_MANIFEST " + json.dumps(dict(source_commit=SOURCE_COMMIT, files=uploads),
                                          separators=(",", ":")), flush=True)
        print("COMPACT_VERDICT " + json.dumps(verdict, separators=(",", ":")), flush=True)
    return 0 if verdict["status"] == "REGENERATED_AUDITED_BLOBS_UPLOADED" else 1


if __name__ == "__main__":
    raise SystemExit(main())
