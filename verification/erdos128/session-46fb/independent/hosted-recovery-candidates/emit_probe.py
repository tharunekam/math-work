#!/usr/bin/env python3
"""Publish one source-bound conditional D2 leaf candidate, never a Lean verdict.

Session sess-20261214-0605-46fb. The active emit object names an immutable
committed hosted-search archive and one exact leaf. This helper does not modify
active.json, freeze a request, run Lean, or assert the full donor.
"""
import argparse
from datetime import datetime, timezone
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import sys
import tarfile
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import Recorder, binding, write_json
import remote_publish
from remote_publish import BRANCH, PREFIX, SESSION, git, publish
from schema import source_gate

EMITTER_REL = PREFIX + "/independent/compact14-emitter/emit_leaf.py"
EMITTER_BLOB = "8cb2e7a097693947975230cc1eefe58f19dcb61a"
EMITTER_SHA256 = "1a71f4af557b6d5103e9949d9b34bc4f5233543373aa6b921fb48ea04c2e36d8"
REVIEWER_SHA256 = "2f126b2be3d590a544f4080c63866a77f21fd2a4a42039fbc93e94005c40bb9a"
DOMAIN_BINDING = "6858a261082cba00d4f29b0a8c3205a3b5031bdc8e314681623e9c2b625df944"
PROFILE = "compact14_1a4f_054d3f13"
PROFILE_SHA256 = "2750addac7103ad171bfd0e92d3a8071122b17e216fc1be6037cf0ac1cbb4618"
HEX40 = re.compile(r"[0-9a-f]{40}")
HEX64 = re.compile(r"[0-9a-f]{64}")
LEAF = re.compile(r"leaf-([0-9]{5,})\.json")
MODULE = re.compile(r"E128Session46fb\.([A-Za-z][A-Za-z0-9_]*)")
ATTEMPT = re.compile(r"[A-Za-z0-9][A-Za-z0-9_-]{0,80}")
PROBE_ROOT = PREFIX + "/independent/compact14-emitter/probes/"
ARCHIVE = re.compile(re.escape(PREFIX) + r"/hosted-search/([0-9]+)/block-([1-9][0-9]*)-snapshot\.tar\.gz")
MAX_COMPRESSED = 64 * 1024 * 1024
MAX_EXPANDED = 256 * 1024 * 1024
MAX_MEMBER = 16 * 1024 * 1024
FIELDS = {"source_commit", "archive_path", "archive_git_blob", "record_name",
          "record_sha256", "module", "output_prefix"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def utc():
    return datetime.now(timezone.utc).isoformat()


def read_json(raw):
    def unique(pairs):
        out = {}
        for key, value in pairs:
            require(key not in out, "duplicate JSON key: " + key)
            out[key] = value
        return out
    def reject(value):
        raise ValueError("nonfinite JSON number: " + value)
    return json.loads(raw, object_pairs_hook=unique, parse_constant=reject)


def canonical_path(value):
    require(type(value) is str and re.fullmatch(r"[A-Za-z0-9_./-]+", value),
            "noncanonical path characters")
    require(all(p not in {"", ".", ".."} for p in value.split("/")), "path escapes scope")
    return value


def validate_emit(value):
    require(type(value) is dict and set(value) == FIELDS, "emit must contain the exact seven fields")
    for field, regex in (("source_commit", HEX40), ("archive_git_blob", HEX40), ("record_sha256", HEX64)):
        require(type(value[field]) is str and regex.fullmatch(value[field]), field + " must be an exact hash")
    archive = canonical_path(value["archive_path"])
    match = ARCHIVE.fullmatch(archive)
    require(match is not None, "archive must be a committed owned hosted-search snapshot")
    leaf = value["record_name"]
    require(type(leaf) is str and LEAF.fullmatch(leaf) and int(LEAF.fullmatch(leaf)[1]) > 0,
            "record_name must be one leaf basename")
    require(type(value["module"]) is str and MODULE.fullmatch(value["module"]), "one owned Lean module required")
    output = canonical_path(value["output_prefix"])
    require(output.startswith(PROBE_ROOT), "output must stay in the owned probes directory")
    attempt = output[len(PROBE_ROOT):]
    require(ATTEMPT.fullmatch(attempt), "one immutable output attempt name required")
    root = "block-" + match[2] + "-snapshot"
    return {
        "attempt": attempt, "snapshot_root": root,
        "member": root + "/" + leaf, "manifest_member": root + "/snapshot.json",
        "audit_path": archive.removesuffix("-snapshot.tar.gz") + "-audit.json",
        "lean_path": "lemmas/E128Session46fb/" + MODULE.fullmatch(value["module"])[1] + ".lean",
        "contract_path": PREFIX + "/harness/contracts/" + attempt + ".lean",
        "spec_path": PREFIX + "/harness/specs/" + attempt + ".json",
    }


class LimitedReader:
    def __init__(self, reader, maximum):
        self.reader, self.maximum, self.used = reader, maximum, 0
    def read(self, amount=-1):
        remaining = self.maximum - self.used
        if amount < 0 or amount > remaining + 1:
            amount = remaining + 1
        data = self.reader.read(amount)
        self.used += len(data)
        require(self.used <= self.maximum, "expanded archive exceeds its bound")
        return data


def extract_record(raw, config, layout):
    require(len(raw) <= MAX_COMPRESSED, "compressed archive exceeds its bound")
    found, seen, count, last_end = {}, set(), 0, 0
    with gzip.GzipFile(fileobj=io.BytesIO(raw), mode="rb") as zipped:
        expanded = LimitedReader(zipped, MAX_EXPANDED).read(MAX_EXPANDED + 1)
    with tarfile.open(fileobj=io.BytesIO(expanded), mode="r:") as archive:
        for info in archive:
            count += 1
            require(count <= 10000, "too many archive members")
            name = canonical_path(info.name)
            require(name.startswith(layout["snapshot_root"] + "/"), "member outside selected snapshot")
            require(name not in seen, "duplicate archive member")
            seen.add(name)
            require(info.type in (tarfile.REGTYPE, tarfile.AREGTYPE) and not info.issparse(),
                    "only ordinary regular files are accepted")
            require(not info.pax_headers, "extended archive metadata is not accepted")
            require(type(info.size) is int and 0 <= info.size <= MAX_MEMBER, "archive member size bound")
            last_end = max(last_end, info.offset_data + ((info.size + 511) // 512) * 512)
            if name in (layout["member"], layout["manifest_member"]):
                stream = archive.extractfile(info)
                require(stream is not None, "selected member cannot be read")
                data = stream.read(info.size + 1)
                require(len(data) == info.size, "selected member length differs")
                found[name] = data
    require(not any(expanded[last_end:]), "nonzero trailing archive payload")
    require(set(found) == {layout["member"], layout["manifest_member"]}, "selected leaf or snapshot manifest missing")
    record = found[layout["member"]]
    require(len(record) <= 4 * 1024 * 1024 and sha(record) == config["record_sha256"], "selected record hash/size differs")
    manifest = read_json(found[layout["manifest_member"]])
    require(manifest.get("schema") == "D2_IMMUTABLE_CACHE_SNAPSHOT_V1", "snapshot schema differs")
    require(type(manifest.get("files")) is list, "snapshot file inventory missing")
    selected = [x for x in manifest["files"] if type(x) is dict and x.get("name") == config["record_name"]]
    require(len(selected) == 1 and type(selected[0].get("bytes")) is int
            and selected[0]["bytes"] == len(record) and selected[0].get("sha256") == sha(record),
            "snapshot inventory does not bind the selected record exactly")
    return record, found[layout["manifest_member"]], manifest, count


def git_file(repo, commit, path, expected_blob=None, maximum=MAX_MEMBER):
    canonical_path(path)
    descriptor = git(repo, "ls-tree", "-z", commit, "--", path).stdout
    match = re.fullmatch(rb"100644 blob ([0-9a-f]{40})\t" + re.escape(path.encode()) + rb"\0", descriptor)
    require(match is not None, "expected one regular committed file: " + path)
    object_id = match[1].decode()
    if expected_blob is not None:
        require(object_id == expected_blob, "committed blob differs: " + path)
    size = git(repo, "cat-file", "-s", object_id).stdout.decode().strip()
    require(size.isdecimal() and int(size) <= maximum, "committed file exceeds bound: " + path)
    raw = git(repo, "show", commit + ":" + path).stdout
    require(len(raw) == int(size) and blob(raw) == object_id, "Git object bytes changed: " + path)
    return raw, {"path": path, "commit": commit, "git_blob": object_id, "bytes": len(raw), "sha256": sha(raw)}


def safe_new_path(repo, relative):
    canonical_path(relative)
    target = repo / relative
    current = target
    while current != repo:
        require(not current.is_symlink(), "symlink in output path: " + relative)
        current = current.parent
    require(target.resolve().is_relative_to(repo), "resolved output escapes repository")
    require(not target.exists(), "refuse to overwrite output: " + relative)
    return target


def require_new_in_git(repo, reference, relative):
    require(not git(repo, "ls-tree", "-z", reference, "--", relative).stdout,
            "output already exists at " + reference + ": " + relative)


def selfcheck():
    cfg = {
        "source_commit": "1" * 40,
        "archive_path": PREFIX + "/hosted-search/123/block-1-snapshot.tar.gz",
        "archive_git_blob": "2" * 40, "record_name": "leaf-00014.json",
        "record_sha256": sha(b"record"), "module": "E128Session46fb.Probe14",
        "output_prefix": PROBE_ROOT + "unit-probe",
    }
    layout = validate_emit(cfg)
    checks = 1
    def rejected(call):
        nonlocal checks
        try:
            call()
        except (ValueError, tarfile.TarError, OSError):
            checks += 1
        else:
            raise AssertionError("rejection check unexpectedly accepted")
    for key, value in (
        ("source_commit", "branch"),
        ("archive_path", PREFIX + "/hosted-search/123/../outside.tar.gz"),
        ("record_name", "../leaf-00014.json"),
        ("module", "E128Session1a4f.Foreign"),
        ("output_prefix", PROBE_ROOT + "../escape"),
    ):
        bad = dict(cfg)
        bad[key] = value
        rejected(lambda bad=bad: validate_emit(bad))
    manifest = {"schema": "D2_IMMUTABLE_CACHE_SNAPSHOT_V1", "files": [
        {"name": cfg["record_name"], "bytes": 6, "sha256": sha(b"record")}]}
    def make_tar(extra=None, wrong_manifest=False):
        mem = io.BytesIO()
        with tarfile.open(fileobj=mem, mode="w") as archive:
            body = json.dumps(manifest if not wrong_manifest else {"schema": manifest["schema"], "files": []}).encode()
            entries = [(layout["member"], b"record"), (layout["manifest_member"], body)]
            for name, raw in entries:
                info = tarfile.TarInfo(name)
                info.size = len(raw)
                archive.addfile(info, io.BytesIO(raw))
            if extra is not None:
                info, raw = extra
                archive.addfile(info, io.BytesIO(raw) if raw is not None else None)
        return gzip.compress(mem.getvalue(), mtime=0)
    raw = make_tar()
    record, _, _, _ = extract_record(raw, cfg, layout)
    require(record == b"record", "selected member extraction changed bytes")
    checks += 1
    bad = dict(cfg, record_sha256="0" * 64)
    rejected(lambda: extract_record(raw, bad, layout))
    duplicate = tarfile.TarInfo(layout["member"])
    duplicate.size = 6
    rejected(lambda: extract_record(make_tar((duplicate, b"record")), cfg, layout))
    link = tarfile.TarInfo(layout["snapshot_root"] + "/link")
    link.type, link.linkname = tarfile.SYMTYPE, "../outside"
    rejected(lambda: extract_record(make_tar((link, None)), cfg, layout))
    escape = tarfile.TarInfo(layout["snapshot_root"] + "/../outside")
    escape.size = 1
    rejected(lambda: extract_record(make_tar((escape, b"x")), cfg, layout))
    rejected(lambda: extract_record(make_tar(wrong_manifest=True), cfg, layout))
    allowed = getattr(remote_publish, "allowed_publish_path", None)
    require(callable(allowed), "reviewed owned Lean publish extension is required")
    for name in (PREFIX + "/probes/a.json", "lemmas/E128Session46fb/Probe14.lean"):
        require(allowed(name), "owned publication path rejected")
        checks += 1
    for name in ("lemmas/E128Session1a4f/Proof.lean", "lemmas/E128Session46fb/../Other.lean",
                 PREFIX + "/../other.json", PREFIX + "/*", "/tmp/file", PREFIX + "//x"):
        require(not allowed(name), "foreign or noncanonical publication path accepted")
        checks += 1
    print(json.dumps({"status": "emit_probe_selfcheck_passed", "checks": checks,
                      "Lean_acceptance": False, "full_D2_donor_proved": False}, sort_keys=True))


def execute(repo):
    require(os.environ.get("GITHUB_ACTIONS") == "true", "hosted execution only")
    repo = repo.resolve()
    require(git(repo, "rev-parse", "--show-toplevel").stdout.decode().strip() == str(repo), "repository root differs")
    control = os.environ.get("GITHUB_SHA", "")
    require(HEX40.fullmatch(control) and git(repo, "rev-parse", "HEAD").stdout.decode().strip() == control,
            "checkout must equal the immutable triggering commit")
    active_path = PREFIX + "/harness/active.json"
    active_raw, active_binding = git_file(repo, control, active_path)
    require((repo / active_path).read_bytes() == active_raw, "active control file differs from its commit")
    active = read_json(active_raw)
    require(active.get("action") == "emit", "this helper requires action=emit")
    cfg = active["emit"]
    layout = validate_emit(cfg)
    allowed = getattr(remote_publish, "allowed_publish_path", None)
    require(callable(allowed), "reviewed owned Lean publish extension is required")
    top_paths = [cfg["output_prefix"], layout["lean_path"], layout["contract_path"], layout["spec_path"]]
    require(all(allowed(p) for p in top_paths), "output path is not approved by the publisher")
    require(not git(repo, "status", "--porcelain", "--untracked-files=no").stdout, "checkout contains tracked changes")
    git(repo, "config", "user.name", "tharunekam")
    git(repo, "config", "user.email", "tharunekam@users.noreply.github.com")
    git(repo, "checkout", "-b", BRANCH)
    sparse = git(repo, "config", "--bool", "--get", "core.sparseCheckout", check=False)
    if sparse.returncode == 0 and sparse.stdout.strip() == b"true":
        git(repo, "sparse-checkout", "add", "lemmas/E128Session46fb")
    git(repo, "fetch", "--filter=blob:none", "--depth=1", "--no-tags", "origin", cfg["source_commit"])
    require(git(repo, "rev-parse", cfg["source_commit"] + "^{commit}").stdout.decode().strip() == cfg["source_commit"],
            "archive source commit differs")
    git(repo, "fetch", "--no-tags", "origin", "refs/heads/" + BRANCH)
    remote_start = git(repo, "rev-parse", "FETCH_HEAD").stdout.decode().strip()
    for path in top_paths:
        safe_new_path(repo, path)
        require_new_in_git(repo, control, path)
        require_new_in_git(repo, remote_start, path)
    archive_raw, archive_binding = git_file(repo, cfg["source_commit"], cfg["archive_path"],
                                            cfg["archive_git_blob"], MAX_COMPRESSED)
    record, manifest_raw, manifest, archive_members = extract_record(archive_raw, cfg, layout)
    audit_raw, audit_binding = git_file(repo, cfg["source_commit"], layout["audit_path"])
    audit = read_json(audit_raw)
    record_object = read_json(record)
    require(manifest.get("binding") == DOMAIN_BINDING and manifest.get("domain") == record_object.get("domain")
            and manifest.get("sources") == record_object.get("sources"), "snapshot source/domain binding differs")
    require(audit.get("status") in {"partial_exact_pass_with_open_frontier", "complete_oriented_domain_exact_pass"},
            "independent archive audit did not pass its exact arithmetic scope")
    require(audit.get("reviewer_sha256") == REVIEWER_SHA256 and audit.get("binding") == DOMAIN_BINDING,
            "independent archive audit identity differs")
    require(audit.get("snapshot_sha256") == sha(manifest_raw) and audit.get("snapshot_files") == manifest["files"],
            "independent audit does not bind this exact archive snapshot")
    require(audit.get("domain") == manifest["domain"], "independent audit domain differs")
    details = [x for x in audit.get("leaf_details", []) if x.get("record") == cfg["record_name"]]
    require(len(details) == 1 and details[0].get("leaf_tag") == "q", "audit does not contain the selected single q leaf")
    emitter_raw, emitter_binding = git_file(repo, control, EMITTER_REL, EMITTER_BLOB)
    require(sha(emitter_raw) == EMITTER_SHA256, "reviewed emitter bytes differ")
    profile_raw, profile_binding = git_file(repo, control, PREFIX + "/harness/compact14-draft/compact14.json")
    require(sha(profile_raw) == PROFILE_SHA256, "reviewed Compact14 profile differs")
    profile = read_json(profile_raw)
    require(profile["profile"] == PROFILE and len(profile["modules"]) == 6 and len(profile["theorems"]) == 5,
            "Compact14 closure/audit count differs")
    helper_rel = PREFIX + "/harness/emit_probe.py"
    helper_raw, helper_binding = git_file(repo, control, helper_rel)
    require(Path(__file__).read_bytes() == helper_raw, "running helper differs from committed bytes")
    out = safe_new_path(repo, cfg["output_prefix"])
    out.mkdir(parents=True)
    logs = Recorder(out / "commands")
    result = {
        "schema_version": 1, "session_id": SESSION, "status": "running",
        "scope": "conditional_leaf_source_generation_only", "control_commit": control,
        "remote_head_before_generation": remote_start, "started_at_utc": utc(),
        "active_binding": active_binding, "archive_binding": archive_binding,
        "archive_member": layout["member"], "archive_members_inspected": archive_members,
        "record_sha256": sha(record), "snapshot_sha256": sha(manifest_raw),
        "independent_audit_binding": audit_binding, "emitter_binding": emitter_binding,
        "helper_binding": helper_binding, "compact14_profile_binding": profile_binding,
        "Lean_acceptance": False, "full_D2_donor_proved": False, "registered_stock_verdict": None,
    }
    write_json(out / "probe-receipt.json", result)
    try:
        (out / "input-record.json").write_bytes(record)
        (out / "snapshot.json").write_bytes(manifest_raw)
        (out / "independent-archive-audit.json").write_bytes(audit_raw)
        (out / "emitter.py").write_bytes(emitter_raw)
        (out / "helper-source.py").write_bytes(helper_raw)
        (out / "compact14-profile.json").write_bytes(profile_raw)
        with tempfile.TemporaryDirectory(prefix="e12846fb-emit-", dir=os.environ["RUNNER_TEMP"]) as temporary:
            temp = Path(temporary)
            env = {"PATH": os.environ.get("PATH", ""), "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "TMPDIR": temporary}
            compile_code = "import py_compile,sys;py_compile.compile(sys.argv[1],cfile=sys.argv[2],doraise=True)"
            logs.run("compile-helper", [sys.executable, "-I", "-c", compile_code,
                     str(Path(__file__).resolve()), str(temp / "helper.pyc")], cwd=repo, env=env, timeout=60)
            _, own_stdout, _ = logs.run("helper-selfcheck", [sys.executable, "-I", str(Path(__file__).resolve()), "--self-check"],
                                        cwd=repo, env=env, timeout=120)
            require(read_json(own_stdout)["status"] == "emit_probe_selfcheck_passed", "helper selfcheck receipt differs")
            logs.run("compile-emitter", [sys.executable, "-I", "-c", compile_code,
                     str(out / "emitter.py"), str(temp / "emitter.pyc")], cwd=repo, env=env, timeout=60)
            _, self_stdout, _ = logs.run("emitter-selfcheck", [sys.executable, "-I", str(out / "emitter.py"), "--self-check"],
                                         cwd=repo, env=env, timeout=120)
            require(read_json(self_stdout)["status"] == "synthetic_non_grid_arithmetic_passed", "emitter selfcheck receipt differs")
            generated = temp / "generated"
            logs.run("emit-selected-leaf", [sys.executable, "-I", str(out / "emitter.py"),
                     "--input", str(out / "input-record.json"), "--input-sha256", cfg["record_sha256"],
                     "--module", cfg["module"], "--output", str(generated)], cwd=repo, env=env, timeout=600)
            receipt_raw = (generated / "generation-receipt.json").read_bytes()
            generation = read_json(receipt_raw)
            candidate = (generated / "Candidate.lean").read_bytes()
            contract = (generated / "Expected.lean").read_bytes()
            integers = (generated / "integer-data.json").read_bytes()
            require((generated / "input-record.json").read_bytes() == record, "emitter changed input bytes")
            require(generation.get("status") == "EXACT_INTEGER_CONDITIONAL_SOURCE_EMITTED_NOT_LEAN_CHECKED"
                    and generation.get("scope") == "conditional_leaf_only", "emitter scope differs")
            require(generation.get("input_sha256") == sha(record) and generation.get("generator_sha256") == EMITTER_SHA256,
                    "emitter source/input receipt differs")
            require(generation.get("module") == cfg["module"] and generation.get("target_path") == layout["lean_path"],
                    "emitter module target differs")
            own_names = [cfg["module"] + ".checked", cfg["module"] + ".conditional"]
            contract_names = ["E128Expected46fb.conditional_leaf_type"]
            require(generation.get("theorems") == own_names and generation.get("contract_theorems") == contract_names,
                    "actual named theorem coverage differs")
            require(generation.get("Lean_acceptance") is False and generation.get("full_D2_donor_proved") is False
                    and generation.get("registered_stock_verdict") is None, "unsupported proof acceptance")
            require(generation.get("lean_sha256") == sha(candidate) and generation.get("contract_sha256") == sha(contract)
                    and generation.get("integer_data_sha256") == sha(integers), "generated file hashes differ")
            require(generation.get("matrix_entries_checked") == 196 and generation.get("integer_fraction_identity_checked") is True
                    and generation.get("capacity_roundtrips_checked") is True, "exact integer checks missing")
            for field in ("products", "halves", "squares"):
                require(generation[field] == details[0][field], "selected audit term count differs")
            require(generation["path_rows"] == details[0]["depth"], "selected audit signed path depth differs")
            require(sha((out / "emitter.py").read_bytes()) == EMITTER_SHA256
                    and (out / "input-record.json").read_bytes() == record, "inputs changed during generation")
            available = {"Interpolation", "W160Mask", "SupportLift", "VegaDonors"}
            available.update(x["module"] for x in profile["modules"])
            source_gate(candidate, available, layout["lean_path"])
            source_gate(contract, available | {cfg["module"]}, layout["contract_path"])
            for name, data in (("Candidate.lean", candidate), ("Expected.lean", contract),
                               ("integer-data.json", integers), ("generation-receipt.json", receipt_raw)):
                (out / name).write_bytes(data)
            lean_target = safe_new_path(repo, layout["lean_path"])
            contract_target = safe_new_path(repo, layout["contract_path"])
            lean_target.parent.mkdir(parents=True, exist_ok=True)
            contract_target.parent.mkdir(parents=True, exist_ok=True)
            lean_target.write_bytes(candidate)
            contract_target.write_bytes(contract)
        result.update(
            status="CONDITIONAL_SOURCE_READY_FOR_SEPARATE_FREEZE_AND_LEAN_CHECK",
            ended_at_utc=utc(), generated_lean_path=layout["lean_path"],
            actual_contract_path=layout["contract_path"],
            emitter_declared_contract_template=generation["contract_target"],
            spec_path=layout["spec_path"], module=cfg["module"],
            own_theorems=own_names, contract_theorems=contract_names,
            borrowed_theorems=profile["theorems"], total_named_axiom_targets=8,
            source_modules_before_contract=11, compile_kernel_pairs_in_later_run=12,
            generation_receipt=binding(out / "generation-receipt.json"),
            selected_leaf_independent_detail=details[0],
            input_record=binding(out / "input-record.json"),
            candidate=binding(out / "Candidate.lean"), literal_contract=binding(out / "Expected.lean"),
        )
        write_json(out / "probe-receipt.json", result)
        logs.index()
        data_paths = sorted(p.relative_to(repo).as_posix() for p in out.rglob("*") if p.is_file())
        spec = {
            "schema_version": 1, "mode": "support_lemma", "dependency_profile": PROFILE,
            "modules": [{"module": cfg["module"], "path": layout["lean_path"]}],
            "theorems": own_names, "contract_path": layout["contract_path"],
            "contract_theorems": contract_names, "contract_imports": [cfg["module"]],
            "data": data_paths, "compile_timeout_seconds": 1200,
            "kernel_timeout_seconds": 900, "total_timeout_seconds": 5400,
            "scope": "One exact conditional q leaf; every base and signed branch row remains a premise.",
        }
        spec_target = safe_new_path(repo, layout["spec_path"])
        spec_target.parent.mkdir(parents=True, exist_ok=True)
        write_json(spec_target, spec)
        require((repo / active_path).read_bytes() == active_raw, "active.json changed before publication")
        paths = data_paths + [layout["lean_path"], layout["contract_path"], layout["spec_path"]]
        require(all(allowed(p) for p in paths), "unexpected publication path")
        require(not git(repo, "diff", "--cached", "--name-only").stdout, "unexpected pre-staged changes")
        publish(repo, paths, "checkpoint: exact conditional q-leaf source " + layout["attempt"])
        print("CONDITIONAL_Q_LEAF_SOURCE_PUBLISHED_NO_LEAN_VERDICT", flush=True)
    except Exception as exc:
        result.update(status="FAILED_NO_ACCEPTANCE", ended_at_utc=utc(), error=type(exc).__name__ + ": " + str(exc))
        write_json(out / "probe-receipt.json", result)
        logs.index()
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path)
    parser.add_argument("--self-check", action="store_true")
    args = parser.parse_args()
    if args.self_check:
        selfcheck()
    else:
        require(args.repository is not None, "--repository is required")
        execute(args.repository)


if __name__ == "__main__":
    main()
