"""Audit the original accepted W842 archive using read-only requests."""
import base64
from datetime import datetime, timezone
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import traceback
from urllib.error import HTTPError
from urllib.parse import quote
from urllib.request import Request, urlopen
import zipfile

CONFIG = json.loads(Path(sys.argv[2]).read_bytes())
OUTPUT = Path(sys.argv[1]).resolve()
OUTPUT.mkdir(parents=True, exist_ok=True)

def utc():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")

def sha256(raw):
    return hashlib.sha256(raw).hexdigest()

def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def save_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

def api(repository, suffix, binary=False):
    raw = subprocess.check_output(
        ["gh", "api", "--method", "GET", "repos/" + repository + "/" + suffix],
        timeout=120,
    )
    return raw if binary else json.loads(raw)

def source_file(repository, head, path, expected=None):
    entry = api(repository, "contents/" + quote(path, safe="/") + "?ref=" + quote(head, safe=""))
    if entry.get("encoding") == "base64":
        raw = base64.b64decode(entry["content"])
    else:
        obj = api(repository, "git/blobs/" + entry["sha"])
        assert obj["encoding"] == "base64"
        raw = base64.b64decode(obj["content"])
    assert git_blob(raw) == entry["sha"]
    if expected is not None:
        assert entry["sha"] == expected
    return raw, entry["sha"]

def print_file(name, raw):
    print("BEGIN ORIGINAL FILE " + name + " " + sha256(raw), flush=True)
    print(raw.decode("utf-8"), end="", flush=True)
    print("\nEND ORIGINAL FILE", flush=True)

def audit():
    cfg = CONFIG
    repository = cfg["repository"]
    descriptor = api(repository, "actions/artifacts/" + str(cfg["artifact"]))
    run = api(repository, "actions/runs/" + str(cfg["run"]))
    job = api(repository, "actions/jobs/" + str(cfg["job"]))
    for name, obj in (("artifact", descriptor), ("run", run), ("job", job)):
        save_json(OUTPUT / ("original-" + name + "-metadata.json"), obj)
    assert descriptor["id"] == cfg["artifact"]
    assert descriptor["digest"] == "sha256:" + cfg["archive_sha256"]
    assert descriptor["size_in_bytes"] == cfg["archive_bytes"]
    assert descriptor["workflow_run"]["id"] == run["id"] == job["run_id"] == cfg["run"]
    assert descriptor["workflow_run"]["head_sha"] == run["head_sha"] == cfg["head"]
    assert job["id"] == cfg["job"]
    assert run["status"] == job["status"] == "completed"
    assert run["conclusion"] == job["conclusion"] == "success"
    assert all(step["conclusion"] in ("success", "skipped") for step in job["steps"])
    raw = api(repository, "actions/artifacts/" + str(cfg["artifact"]) + "/zip", binary=True)
    assert len(raw) == cfg["archive_bytes"]
    assert sha256(raw) == cfg["archive_sha256"]
    (OUTPUT / "original.zip").write_bytes(raw)
    print("BEGIN ORIGINAL ZIP BASE64 " + cfg["label"] + " " + sha256(raw), flush=True)
    encoded = base64.b64encode(raw).decode()
    for start in range(0, len(encoded), 4000):
        print(encoded[start:start + 4000], flush=True)
    print("END ORIGINAL ZIP BASE64 " + cfg["label"], flush=True)

    members = {}
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        assert archive.testzip() is None
        for entry in archive.infolist():
            if entry.is_dir():
                continue
            name = entry.filename
            parts = PurePosixPath(name)
            assert not parts.is_absolute() and ".." not in parts.parts and "\\" not in name
            assert name not in members
            members[name] = archive.read(entry)
    manifest = {}
    for line in members["SHA256SUMS"].decode().splitlines():
        match = re.fullmatch(r"([0-9a-f]{64}) [ *](?:\./)?(.+)", line)
        assert match and match[2] not in manifest
        manifest[match[2]] = match[1]
    assert set(manifest) == set(members) - {"SHA256SUMS"}
    for name, expected in manifest.items():
        assert sha256(members[name]) == expected, name
    for name, data in members.items():
        target = OUTPUT / "extracted" / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    for name in sorted(members):
        basename = PurePosixPath(name).name
        if any(word in basename for word in ("verdict", "stdout", "stderr")) or basename in {
            "checker.log", "checker.exit", "command.txt", "lint.json", "inputs.json",
            "lean-version.txt", "package-pins.tsv", "run-url.txt", "job-state.txt"
        }:
            print_file(name, members[name])

    proof, proof_blob = source_file(repository, cfg["head"], cfg["source_path"], cfg["source_blob"])
    assert proof == members["sources/Solution.lean"]
    assert len(proof) == cfg["source_bytes"]
    assert sha256(proof) == cfg["source_sha256"]
    request = cfg["request"]
    binding = json.loads(members["inputs.json"])
    assert binding == {"worker": cfg["head"], "formal": cfg["formal"], **request}
    assert members["checker.exit"].decode().strip() == "0"
    assert members["job-state.txt"].decode().strip() == "success"
    assert members["command.txt"].decode().strip() == "bash /repo/tools/check.sh " + cfg["file"] + " /out/verdict.json"
    assert members["run-url.txt"].decode().strip() == (
        "https://github.com/" + repository + "/actions/runs/" + str(cfg["run"]) + "/attempts/1"
    )

    bound_files = []
    def retain(repository, head, path, expected=None, directory="bound-sources"):
        data, oid = source_file(repository, head, path, expected)
        target = OUTPUT / directory / repository / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        bound_files.append({"repository": repository, "commit": head, "path": path,
                            "git_blob": oid, "bytes": len(data), "sha256": sha256(data)})
        return data

    for field in ("workflow", "preparation", "request"):
        retain(repository, cfg["head"], cfg[field + "_path"], cfg[field + "_blob"])
    canonical_repo = cfg["canonical_repository"]
    canonical = request["canonical"]
    for path, expected in request["ancestors"].items():
        retain(canonical_repo, canonical, path, expected)
    catalog = json.loads(retain(canonical_repo, canonical, "data/catalog.json", request["catalog"]))
    assert catalog["meta"]["upstreamCommit"] == cfg["formal"]
    root_tree = api(canonical_repo, "git/trees/" + canonical)
    tools_entry = next(item for item in root_tree["tree"] if item["path"] == "tools")
    assert tools_entry["sha"] == request["tools_tree"]
    tool_tree = api(canonical_repo, "git/trees/" + request["tools_tree"])
    save_json(OUTPUT / "canonical-tools-tree.json", tool_tree)
    tools_by_name = {item["path"]: item["sha"] for item in tool_tree["tree"]}
    for filename in ("check.sh", "lint.py", "oma_audit.lean"):
        retain(canonical_repo, canonical, "tools/" + filename, tools_by_name[filename])
    package_manifest = json.loads(retain(cfg["formal_repository"], cfg["formal"], "lake-manifest.json"))
    toolchain = retain(cfg["formal_repository"], cfg["formal"], "lean-toolchain").decode().strip()
    assert toolchain == "leanprover/lean4:v4.33.1"
    packages = dict(row.split("\t") for row in members["package-pins.tsv"].decode().splitlines())
    assert packages == {entry["name"]: entry["rev"] for entry in package_manifest["packages"]}
    assert packages["mathlib"] == cfg["mathlib"]
    compiler = members["lean-version.txt"].decode().strip()
    assert "version 4.33.1" in compiler and cfg["compiler"] in compiler

    lint = json.loads(members["lint.json"])
    verdict = json.loads(members["verdict.json"])
    for document in (lint, verdict):
        assert document["file"] == cfg["file"]
        assert document["target"] == cfg["target"]
        assert document["theorem"] == "OMA.solution"
        assert document["type"] == "step"
        assert document["ok"] is True and document["errors"] == []
        assert document["prerequisite"] == "reductions/opg-exact-colorings-of-graphs.R2.H1.R1.lean"
    assert verdict["verdict"] == "accepted"
    assert verdict["reason"] == "kernel accepted; axioms within propext, Classical.choice, Quot.sound"
    log = verdict["log"]
    markers = re.findall(r"(?m)^OMA_AUDIT_[0-9a-f]+$", log)
    assert len(markers) == 1
    after_marker = log.split(markers[0], 1)[1]
    report = re.findall(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]", after_marker)
    no_axioms = "'OMA.solution' does not depend on any axioms" in after_marker
    assert len(report) + int(no_axioms) == 1
    axioms = sorted({word.strip() for word in report[0].replace("\n", " ").split(",") if word.strip()}) if report else []
    assert set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}
    console = api(repository, "actions/jobs/" + str(cfg["job"]) + "/logs", binary=True)
    (OUTPUT / "original-job.log").write_bytes(console)
    result = {
        "audit": "passed", "checked_at": utc(), "original": cfg,
        "original_verdict": verdict, "original_manifest_entries": len(manifest),
        "original_member_sha256": {name: sha256(data) for name, data in members.items()},
        "original_archive_git_blob": git_blob(raw), "original_verdict_git_blob": git_blob(members["verdict.json"]),
        "original_job_log_sha256": sha256(console), "bound_files": bound_files,
        "compiler": compiler, "axioms": axioms, "audit_marker": markers[0],
        "proof_execution": "original successful run only",
        "raw_log_scope": "All original archive members and the full original job console are retained. The upstream verdict log field is limited to its final 6000 characters by the pinned official checker.",
    }
    save_json(OUTPUT / "audit.json", result)
    print("ORIGINAL STOCK AUDIT PASSED " + cfg["label"] + " " + json.dumps({
        "verdict": verdict["verdict"], "target": cfg["target"],
        "source_blob": proof_blob, "source_sha256": sha256(proof),
        "archive_sha256": sha256(raw), "verdict_sha256": sha256(members["verdict.json"]),
        "members": len(manifest), "axioms": axioms,
    }, sort_keys=True), flush=True)

def public_snapshots():
    folder = OUTPUT / "public-snapshots"
    folder.mkdir(exist_ok=True)
    results = []
    for label, url in CONFIG["priority_urls"]:
        observation = {"label": label, "url": url, "requested_at": utc()}
        try:
            request = Request(url, headers={"User-Agent": "math-work-original-receipt-audit/1.0"})
            try:
                response = urlopen(request, timeout=35)
            except HTTPError as error:
                response = error
            with response:
                body = response.read()
                observation.update(status=response.status, final_url=response.url, headers=dict(response.headers))
            (folder / (label + ".body")).write_bytes(body)
            print("BEGIN PUBLIC BODY " + label + " " + sha256(body), flush=True)
            print(body.decode("utf-8", errors="replace"), flush=True)
            print("END PUBLIC BODY " + label, flush=True)
            observation.update(bytes=len(body), sha256=sha256(body))
        except Exception as error:
            observation["error"] = repr(error)
        observation["finished_at"] = utc()
        results.append(observation)
    for branch, paths in (
        ("agent-operations", ("research/agent-operations/CONTROL.json", "tools/agent_claims.py")),
        ("math-fleet-control", ("research/math-fleet/CONTROL.json",)),
    ):
        observation = {"branch": branch, "requested_at": utc(), "files": []}
        try:
            ref = api(CONFIG["repository"], "git/ref/heads/" + branch)
            head = ref["object"]["sha"]
            observation["commit"] = head
            save_json(folder / (branch + "-ref.json"), ref)
            for path in paths:
                body, oid = source_file(CONFIG["repository"], head, path)
                target = folder / branch / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(body)
                observation["files"].append({"path": path, "blob": oid, "sha256": sha256(body), "bytes": len(body)})
        except Exception as error:
            observation["error"] = repr(error)
        observation["finished_at"] = utc()
        results.append(observation)
    save_json(folder / "observations.json", results)
    print("READ ONLY PUBLIC OBSERVATIONS " + json.dumps(results, sort_keys=True), flush=True)

failed = False
try:
    audit()
except Exception:
    failed = True
    details = traceback.format_exc()
    (OUTPUT / "audit-error.txt").write_text(details)
    print(details, flush=True)
finally:
    if CONFIG.get("include_public_snapshots", True):
        public_snapshots()
raise SystemExit(int(failed))
