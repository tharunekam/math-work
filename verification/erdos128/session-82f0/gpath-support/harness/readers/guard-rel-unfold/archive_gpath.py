#!/usr/bin/env python3
"""Stage a lossless original-stream GPath adapter receipt, without compiled objects."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import zipfile


def binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def dump(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes((json.dumps(value, indent=2, sort_keys=True) + "\n").encode())


parser = argparse.ArgumentParser()
parser.add_argument("--directory", required=True, type=Path)
parser.add_argument("--repository", required=True, type=Path)
args = parser.parse_args()
directory, repository = args.directory, args.repository
auth_path = directory / "authenticated-receipt.json"
passed = auth_path.exists()
if not passed:
    auth_path = directory / "authenticated-failure.json"
auth = json.loads(auth_path.read_bytes())
assert auth["status"] == ("AUTHENTICATED_CONDITIONAL_GPATH_SUPPORT_PASS" if passed
                          else "AUTHENTICATED_MODULE_STAGE_FAILURE")
assert auth["support_scope"] == "bind-gpath11-to-original-heavy-supports"
prefix = "verification/erdos128/session-82f0/gpath-support"
destination = repository / prefix / "harness/receipts" / str(auth["run_id"])
assert not destination.exists(), "Do not overwrite an existing receipt packet"
raws = sorted(p for p in (directory / "raw").rglob("*") if p.is_file())
assert len(raws) == auth["raw_files_preserved"]
for path in raws:
    rel = path.relative_to(directory / "raw")
    data = path.read_bytes()
    assert binding(data) == auth["members"][rel.as_posix()]
    target = destination / "raw" / rel
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
for name in [auth_path.name, "github-jobs.json", "github-artifacts.json", "github-job.log"]:
    (destination / name).write_bytes((directory / name).read_bytes())
here = Path(__file__).resolve().parent
for name in ["authenticate_gpath.py", "authenticate_gpath_failure.py", "authenticator-adaptation.json", "archive_gpath.py"]:
    (destination / name).write_bytes((here / name).read_bytes())

verdict = json.loads((directory / "raw/e128-gpath-verification/verdict.json").read_bytes())
commands = json.loads((directory / "raw/e128-gpath-verification/commands.json").read_bytes())
profile = {"run_id": auth["run_id"], "source_commit": auth["source_commit"],
           "scope": auth["scope"], "modules": [], "serialized_object_bytes_are_not_peak_memory": True}
with zipfile.ZipFile(directory / "original-artifact.zip") as archive:
    for obj in verdict["objects"]:
        info = archive.getinfo("e128-gpath-verification/objects/" + obj["module"].replace(".", "/") + ".olean")
        stages = [s for s in verdict["stages"] if s["module"] == obj["module"]]
        profile["modules"].append({**obj, "zip_compressed_bytes": info.compress_size,
                                   "seconds": {s["kind"]: commands[s["command_index"]]["seconds"] for s in stages}})
profile["strict_compile_total_seconds"] = sum(m["seconds"].get("strict_compile", 0) for m in profile["modules"])
profile["fresh_kernel_total_seconds"] = sum(m["seconds"].get("fresh_kernel", 0) for m in profile["modules"])
if not passed:
    profile["failed_command"] = auth["failed_command"]
dump(destination / "timing-and-object-profile.json", profile)
controls = []
active = json.loads((directory / "raw/control" / prefix / "harness/active.json").read_bytes())
for path in [prefix + "/harness/active.json", active["request"],
             ".github/workflows/erdos128-gpath-support-session-82f0.yml"]:
    raw = subprocess.check_output(["git", "show", auth["activation_head"] + ":" + path], cwd=repository)
    controls.append({"path": path, **binding(raw)})
dump(destination / "activation-binding.json", {
    "session_id": "sess-20261211-2255-82f0", "activation_commit": auth["activation_head"], "source_commit": auth["source_commit"],
    "run_id": auth["run_id"], "job_id": auth["job_id"],
    "request_sha256": auth["request_sha256"], "controls": controls,
    "full_D1_controls_unchanged_by_this_receipt": True,
    "donor_certificate_or_registered_target_asserted": False,
})
text = ("# Authenticated conditional GPath support adapter " + ("pass" if passed else "failure") + "\n\nSESSION_ID: `sess-20261211-2255-82f0`\n\n"
        + auth["scope"] + "\n\n"
        + "Run https://github.com/tharunekam/math-work/actions/runs/" + str(auth["run_id"])
        + ", job " + str(auth["job_id"]) + "; activation " + auth["activation_head"]
        + ", frozen source " + auth["source_commit"] + ", request " + auth["request_sha256"] + ".\n\n"
        + "Original artifact " + str(auth["artifact_id"]) + " has " + str(auth["artifact_bytes"])
        + " bytes and SHA256 " + auth["artifact_sha256"] + ". Every original ZIP member, source, command stream, "
        + "index and emitted object was independently hashed. The original command records, raw stdout/stderr, "
        + "verdict, runtime bindings, literal guard and complete member index are retained byte-for-byte in this packet. "
        + "Compiled objects and the downloaded ZIP are not duplicated here; their exact hashes and original artifact "
        + "identity remain in the authenticated record.\n\n"
        + "The result retains the complete original GPath11 Endpoint as an explicit premise and transfers fourteen support rows. It supplies no "
        + "donor certificate, all-support coverage or registered E128 acceptance.\n")
(destination / "README.md").write_bytes(text.encode())
files = [{"path": str(p.relative_to(repository)), **binding(p.read_bytes())}
         for p in sorted(destination.rglob("*")) if p.is_file()]
manifest_path = destination / "archive-manifest.json"
dump(manifest_path, {"session_id": "sess-20261211-2255-82f0", "run_id": auth["run_id"], "status": auth["status"], "files": files,
                     "compiled_objects_or_downloaded_zip_copied": False,
                     "all_original_selected_raw_bytes_preserved": True})
files.append({"path": str(manifest_path.relative_to(repository)), **binding(manifest_path.read_bytes())})
ready = directory / "archive-ready.json"
dump(ready, {"session_id": "sess-20261211-2255-82f0", "purpose": "Archive exact scoped GPath adapter receipt; no selector or proof source change", "files": files})
print(json.dumps({"ready_list": str(ready), "files": len(files), "bytes": sum(f["bytes"] for f in files),
                  "status": auth["status"], "destination": str(destination)}))
