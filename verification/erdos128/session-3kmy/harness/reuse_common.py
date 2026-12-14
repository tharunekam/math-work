"""Import eight immutable legacy common objects with explicit cross-run provenance.

This adapter authenticates historical bytes and their original plain compiler logs.
It does not relabel the old run, suppress its warnings, or claim fresh kernel
acceptance. The caller must kernel-check all returned modules under its pinned
current runtime before using them.
"""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import tarfile
import urllib.error
import urllib.parse
import urllib.request
import zipfile

MODULES = ["Interpolation", "Midpoint", "TenPacket", "TenMeaning", "TenCover",
           "TenSymmetry", "TenSigned", "TenCones"]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as stream:
        while block := stream.read(1 << 20):
            digest.update(block)
    return digest.hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def write_json(path, value):
    Path(path).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def download_artifact(spec, repository, directory, env):
    """Read an exact artifact; the GitHub token never follows the redirect."""
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    ident = spec["artifact_id"]
    require(type(ident) is int and ident > 0, "Invalid artifact ID")
    require(re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repository),
            "Invalid repository")
    require(type(spec["bytes"]) is int and 0 < spec["bytes"] <= 300_000_000,
            "Invalid artifact size")
    require(re.fullmatch(r"[a-f0-9]{64}", spec["sha256"]), "Invalid artifact digest")
    target = directory / (str(ident) + ".zip")
    receipt = {"artifact_id": ident, "repository": repository,
               "bytes": spec["bytes"], "sha256": spec["sha256"]}
    if target.is_file():
        require(target.stat().st_size == spec["bytes"] and file_sha(target) == spec["sha256"],
                "Cached artifact identity mismatch")
        receipt["transport"] = "existing_exact_cache"
        return target, receipt
    token = env.get("GH_TOKEN") or env.get("GITHUB_TOKEN")
    require(bool(token), "A read-only Actions token is required for artifact retrieval")
    endpoint = "https://api.github.com/repos/" + repository + "/actions/artifacts/" + str(ident) + "/zip"
    request = urllib.request.Request(endpoint, headers={
        "Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "e128-fin10-verified-legacy-reader"})
    opener = urllib.request.build_opener(NoRedirect())
    try:
        response = opener.open(request, timeout=60)
    except urllib.error.HTTPError as error:
        require(error.code in (301, 302, 303, 307, 308), "Artifact API did not return an archive redirect")
        location = error.headers.get("Location")
        status = error.code
        error.close()
    except Exception:
        raise RuntimeError("Artifact API request failed") from None
    else:
        response.close()
        raise RuntimeError("Artifact API unexpectedly returned a direct response")
    require(location and urllib.parse.urlsplit(location).scheme == "https",
            "Artifact redirect was not HTTPS")
    # This second request intentionally has no Authorization header.
    part = target.with_suffix(".part")
    digest, size = hashlib.sha256(), 0
    try:
        with urllib.request.urlopen(urllib.request.Request(location, headers={
                "User-Agent": "e128-fin10-verified-legacy-reader"}), timeout=120) as payload, part.open("wb") as output:
            payload_status = payload.status
            require(payload_status == 200, "Artifact payload HTTP status")
            while block := payload.read(1 << 20):
                size += len(block)
                require(size <= spec["bytes"], "Artifact payload exceeds exact size")
                digest.update(block)
                output.write(block)
        require(size == spec["bytes"] and digest.hexdigest() == spec["sha256"],
                "Artifact payload size or SHA256 mismatch")
        os.replace(part, target)
    except Exception:
        part.unlink(missing_ok=True)
        raise RuntimeError("Artifact payload retrieval or identity check failed") from None
    receipt.update(transport="github_api_redirect_without_forwarded_token",
                   api_status=status, payload_status=payload_status)
    # No token, signed redirect URL, or response headers are retained.
    return target, receipt


def flat_tar_members(tar):
    members = {}
    for item in tar.getmembers():
        name = item.name.removeprefix("./")
        if name in ("", ".") and item.isdir():
            continue
        require(item.isfile() and re.fullmatch(r"[A-Za-z0-9_.-]+", name),
                "Unsafe tar member")
        require(name not in members, "Duplicate tar member")
        members[name] = item
    return members


def import_common(request, repo, build, evidence, env):
    del repo  # The caller has already authenticated and staged the frozen source tree.
    build, evidence = Path(build), Path(evidence)
    pin = request["common_reuse"]
    require(pin["schema"] == "e128-fin10-common-reuse-v1", "Common-reuse schema")
    require(pin["module_order"] == MODULES, "Exact common-module order")
    require(pin["repository"] == "tharunekam/math-work", "Unexpected source repository")
    require(pin["old_run_id"] == "47988183201"
            and pin["old_event_commit"] == "1fa9bc3cf8301c5f40433fea6adbbc3c6a24d5ff",
            "Historical provenance identity")
    require(pin["objects_artifact"]["artifact_id"] == 16283349479
            and pin["objects_artifact"]["bytes"] == 652176
            and pin["objects_artifact"]["sha256"] == "c29e7c0a18bb55c69ae1486b621ea90d8e189cddcba8fa2366391cfd5cf8a608"
            and pin["logs_artifact"]["artifact_id"] == 16283639073
            and pin["logs_artifact"]["bytes"] == 5291
            and pin["logs_artifact"]["sha256"] == "8d0d579cbd5041d1ba47c0ee62bbba7e2468ffd7ce3a474bdac91ba0ab3b3efd",
            "Observed immutable original artifact pins")
    require(pin["manifest_sha256"] == "7720f17c9463541abb6944a22597edbb5b95158f4638df8f15a11e035a45f4f8"
            and pin["source_plan_sha256"] == "167c4c63b7debd6da3d5cd2f24447f8c1d5f4f0565310eeb73a2c3692b2f1bf3",
            "Observed immutable original manifest/plan pins")
    runtime = json.loads((evidence / "runtime.json").read_bytes())
    current_pins = json.loads(Path(__file__).with_name("pins.json").read_bytes())
    require(runtime["status"] == "prepared" and runtime["pins"] == request["pins"],
            "Current runtime preparation binding")
    require(runtime["package_revisions"] == current_pins["packages"],
            "Current package revision binding")
    require(runtime["compiler_version"] == pin["compiler_version"],
            "Exact legacy/current compiler mismatch")
    require(current_pins["formal_commit"] == pin["runtime"]["formal_conjectures_commit"]
            and current_pins["mathlib_commit"] == pin["runtime"]["mathlib_commit"]
            and current_pins["compiler_commit"] == pin["runtime"]["lean_commit"],
            "Legacy/current formal, Mathlib, or compiler revision mismatch")
    expected = pin["manifest"]
    require(expected["event"] == pin["old_event_commit"]
            and expected["run"] == pin["old_run_id"]
            and expected["compiler"] == pin["compiler_version"]
            and expected["source_plan"] == pin["source_plan_sha256"],
            "Immutable original manifest provenance")
    require(set(expected["checks"]) == set(MODULES)
            and set(expected["objects"]) == {m + ".olean" for m in MODULES},
            "Exact original manifest module set")
    require(set(pin["objects"]) == set(expected["objects"])
            and set(pin["logs"]) == {m + ".log" for m in MODULES} | {"checks.json"},
            "Exact source/object/log index")
    for module in MODULES:
        row = expected["checks"][module]
        require(row["command"] == ["lean", "-j1", "-o", module + ".olean", module + ".lean"]
                and row["exit"] == 0, "Historical compiler command or exit")
        require(file_sha(build / (module + ".lean")) == row["source_sha256"],
                "Staged shared source differs from historical source")

    out = evidence / "imported-common"
    out.mkdir(parents=True, exist_ok=True)
    archive, transport = download_artifact(pin["objects_artifact"], pin["repository"], out, env)
    log_archive, log_transport = download_artifact(pin["logs_artifact"], pin["repository"], out, env)
    logs = {}
    with zipfile.ZipFile(log_archive) as zip_input:
        require(len(zip_input.namelist()) == len(set(zip_input.namelist()))
                and set(zip_input.namelist()) == set(pin["logs"]), "Exact raw-log ZIP members")
        for name, expected_log in pin["logs"].items():
            data = zip_input.read(name)
            require(len(data) == expected_log["bytes"] and sha(data) == expected_log["sha256"],
                    "Original raw-log member binding")
            logs[name] = data
    checks = json.loads(logs["checks.json"])
    require(checks == {k: v for k, v in expected.items() if k != "objects"},
            "Original checks manifest differs from object manifest")
    for module in MODULES:
        data = logs[module + ".log"]
        require(sha(data) == checks["checks"][module]["stdout_sha256"],
                "Original command stdout binding")
        require(not re.search(rb"sorryAx|declaration uses .sorry.|error:", data),
                "Historical error or placeholder diagnostic")
    object_bytes = {}
    with zipfile.ZipFile(archive) as zip_input:
        require(zip_input.namelist() == ["compiled.tar.gz"], "Exact common object ZIP members")
        with zip_input.open("compiled.tar.gz") as stream, tarfile.open(fileobj=stream, mode="r:gz") as tar:
            members = flat_tar_members(tar)
            require(set(members) == set(expected["objects"]) | {"manifest.json"},
                    "Exact common object tar members")
            manifest_bytes = tar.extractfile(members["manifest.json"]).read()
            require(len(manifest_bytes) == pin["manifest_bytes"]
                    and sha(manifest_bytes) == pin["manifest_sha256"]
                    and json.loads(manifest_bytes) == expected, "Original manifest byte binding")
            for name, digest in expected["objects"].items():
                data = tar.extractfile(members[name]).read()
                require(sha(data) == digest == pin["objects"][name]["sha256"]
                        and len(data) == pin["objects"][name]["bytes"], "Historical common object binding")
                object_bytes[name] = data
    raw_dir = out / "raw-logs"
    raw_dir.mkdir(exist_ok=True)
    for name, data in logs.items():
        (raw_dir / name).write_bytes(data)
    (out / "manifest-original.json").write_bytes(manifest_bytes)
    for name, data in object_bytes.items():
        target = build / name
        require(not target.exists() or target.read_bytes() == data,
                "Existing common object differs from immutable old object")
        if not target.exists():
            target.write_bytes(data)
    report = {
        "status": "authenticated_historical_objects_pending_current_kernel",
        "modules": MODULES,
        "provenance": {"old_run_id": pin["old_run_id"], "old_event_commit": pin["old_event_commit"],
                       "source_plan_sha256": pin["source_plan_sha256"], "compiler": pin["compiler_version"],
                       "current_run_id": env.get("GITHUB_RUN_ID"), "current_event_commit": env.get("GITHUB_SHA")},
        "objects": pin["objects"], "source_sha256": {m: expected["checks"][m]["source_sha256"] for m in MODULES},
        "transport": [transport, log_transport],
        "historical_warnings_retained": sum(data.count(b"warning:") for data in logs.values()),
        "historical_warnings_as_errors": False,
        "fresh_current_kernel_required": True,
        "old_same_run_checker_unchanged": True,
        "observed_utc": datetime.now(timezone.utc).isoformat(),
    }
    write_json(out / "authentication.json", report)
    return report

