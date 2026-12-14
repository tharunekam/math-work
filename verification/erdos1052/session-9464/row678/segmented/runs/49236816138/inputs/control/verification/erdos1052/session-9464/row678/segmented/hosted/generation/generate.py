#!/usr/bin/env python3
"""Bounded untrusted full-cursor generation for exact original H3 packet row678."""
import argparse
import datetime as dt
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import time
import traceback

SESSION = "sess-20261214-0558-9464"
SCOPE = "h3_sixholes3593_row678_stream_9464"
PREFIX = "verification/erdos1052/session-9464/row678/segmented/hosted/generation"
WORKFLOW = ".github/workflows/e1052-row678-segment-generate-9464.yml"
CLAIM_PATH = "verification/erdos1052/session-9464/row678/claim.json"
PACKET = "verification/erdos1052/session-9464/row678/segmented"
GENERATOR_COMMIT = "f525aa19cd3f2e5da5f943462c1fb51cf4946d23"
GENERATED_MODULE = "E1052Session9464.Row678.Segmented"
GENERATED_DIR = "E1052Session9464/Row678/Segmented"
PROGRAM_PINS = {
    "GenerateRow678.lean": "239512ccf9686d381155c9e6926b1803b675745273d29149f7a6e8d12d02d4bf",
    "generate_modules.py": "9e22ea4ed746da3957c2b188aa69002d6b24747a79c37e2917495a4ddd6fccd6"
}
CONTRACT_SHA = "3666d77c7e95f93ad6a507b9b3caa6dd63aaa375c39ab25f58da871bfdfb43e0"
HISTORICAL = "8bb9f8242ea40b4aad37bc471d86e4b1268202b0"
TRUSTED_PREFIX = "verification/erdos1052/session-f2f3/h3-grid/resource-batch"
CHECK_SHA = "7c785c19e36176fd8d4bc61138116e173bbfe96707aea4a4ed026d60dea3b478"
INSTALL_SHA = "0242d7bc6b834fedfbe0b177070793f0fb253065e2cecae06e08bfe03ca3b130"
CLAIM_COMMIT = "86482ed4a58dd5f1f0e4da50f2a71788e78d0373"
CLAIM_SHA = "aa4f73aced340f1f4a08f3ff0bd2a2b57a831da543a7793d116a52b2cd168c80"
ROW_CERT = "0x1dae03eb1d75ba03bd7df6a13ad75ed1d75f5bdbebabed75bdf5d5bafeab18e3aeada75dfbdbdef5ffff501baf77eb751d77ef7add7bd6d6fef68000ffa8edadf575d776bebbebebaf5689cff5d4060fb5d6ded5ebab6ffabebdf5a00f76bbdaf7aeae8eb68dff7fffaf5776fbedebbbddef7d5ff6a3ae8ed7db6bef56ed39"
CORE_SOURCE_PINS = {
    "PureNumericDefault": "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c",
    "lemmas.H3ResidualF2f3.Composition": "ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b",
    "lemmas.H3SegmentedF2f3.Adapter": "3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f"
}
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ARCHIVE_SHA = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
NAMES = ["PureNumericDefault", "lemmas.H3ResidualF2f3.Composition",
         "lemmas.H3SegmentedF2f3.Adapter"]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
POLICY = {"lean_heap_mib": 2800, "rss_limit_mib": 3500, "rss_poll_seconds": 0.05,
          "lean_num_threads": 1, "command_timeout_seconds": 300,
          "job_budget_seconds": 1000, "host_headroom_mib": 512}
COMPILE_FLAGS = ["-j1", "-M2800", "-s65536", "--json",
                 "-DElab.async=false", "-DwarningAsError=true"]
FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b|#eval\b|run_cmd\b|"
    r"ofReduceBool|skipKernelTC|trustLevel")

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def info(path):
    raw = Path(path).read_bytes()
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    os.replace(tmp, path)

def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True, timeout=30).strip()

def committed(root, head, rel, expected=None):
    require(re.fullmatch(r"[A-Za-z0-9_./-]+", rel) is not None and
            not PurePosixPath(rel).is_absolute() and ".." not in PurePosixPath(rel).parts,
            "unsafe input path")
    path = root / rel
    require(path.is_file() and not path.is_symlink() and
            path.resolve().is_relative_to(root), "regular input required: " + rel)
    fields = git(root, "ls-tree", head, "--", rel).split()
    value = info(path)
    require(len(fields) == 4 and fields[:2] == ["100644", "blob"] and
            fields[2] == value["git_blob"] and fields[3] == rel,
            "input differs from committed Git blob: " + rel)
    if expected is not None:
        require(all(value[k] == expected[k] for k in ("bytes", "sha256", "git_blob")),
                "input digest mismatch: " + rel)
    return value

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--control", default="control")
    parser.add_argument("--historical", default="historical")
    parser.add_argument("--out", default="result")
    args = parser.parse_args()
    control, historical, out = (Path(v).resolve() for v in
                                (args.control, args.historical, args.out))
    out.mkdir(parents=True, exist_ok=True)
    receipt = {"schema_version": 1, "session_id": SESSION, "scope": SCOPE, "success": False,
               "stock_verdict": None, "whole_H3_proved": False, "packet_index": 678,
               "row_accepted": False, "accepted_packet_indices": [],
               "phase": "untrusted_generation", "generated_proofs_verified": False,
               "started_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
               "resource_policy": POLICY, "commands": [], "modules": {},
               "workflow": {k: os.environ.get(k) for k in
                   ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_REF", "GITHUB_WORKFLOW",
                    "GITHUB_WORKFLOW_REF", "GITHUB_WORKFLOW_SHA", "GITHUB_RUN_ID",
                    "GITHUB_RUN_ATTEMPT", "GITHUB_EVENT_NAME", "RUNNER_OS", "RUNNER_ARCH")}}
    deadline = time.time() + POLICY["job_budget_seconds"]
    tracked = []
    work = out / "native"
    trusted = None

    def retain(root, head, rel, expected=None, archive_group="control"):
        value = committed(root, head, rel, expected)
        tracked.append((root, head, rel, value))
        destination = out / "inputs" / archive_group / rel
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / rel, destination)
        require(info(destination) == value, "preserved input changed")
        return value

    def command(label, argv, cwd):
        prefix = out / "logs" / label
        stdout, stderr = Path(str(prefix) + ".stdout"), Path(str(prefix) + ".stderr")
        rec = None
        try:
            rec, stdout, stderr = trusted.bounded(argv, cwd, prefix, deadline, 300)
        except BaseException as error:
            prefix.parent.mkdir(parents=True, exist_ok=True)
            for p in (stdout, stderr):
                if not p.exists():
                    p.write_bytes(b"")
            rec = {"argv": argv, "cwd": str(cwd), "exit_code": None,
                   "timed_out": False, "memory_limit_hit": False,
                   "exception": repr(error), "stdout_sha256": digest(stdout),
                   "stderr_sha256": digest(stderr)}
            trusted.save(Path(str(prefix) + ".json"), rec)
            raise
        finally:
            if rec is not None:
                receipt["commands"].append({"label": label, **rec})
                save(out / "receipt.json", receipt)
        require(rec["exit_code"] == 0 and not rec["timed_out"] and not rec["memory_limit_hit"],
                "command failed: " + label)
        text = stdout.read_text(errors="replace") + stderr.read_text(errors="replace")
        require("sorryAx" not in text, "forbidden axiom in output: " + label)
        return stdout, stderr

    try:
        save(out / "receipt.json", receipt)
        require(out.name == "result" and control.parent == historical.parent == out.parent,
                "use sibling control, historical and result directories")
        require(os.environ.get("GITHUB_ACTIONS") == "true" and
                os.environ.get("GITHUB_REPOSITORY") == "tharunekam/math-work" and
                os.environ.get("GITHUB_EVENT_NAME") == "push", "expected hosted push workflow")
        require(all(re.fullmatch(r"[1-9][0-9]*", os.environ.get(k, "")) for k in
                    ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")), "hosted run identity")
        head = git(control, "rev-parse", "HEAD")
        require(head == os.environ.get("GITHUB_SHA") and
                git(historical, "rev-parse", "HEAD") == HISTORICAL, "checkout identity")
        receipt.update(control_head=head, historical_head=HISTORICAL)
        launch_path, manifest_path = control / PREFIX / "launch.json", control / PREFIX / "manifest.json"
        for rel in [PREFIX + "/" + n for n in
                    ("generate.py", "manifest.json", "launch.json", "prepared-workflow.yml")]:
            retain(control, head, rel)
        retain(control, head, WORKFLOW)
        launch, manifest = json.loads(launch_path.read_text()), json.loads(manifest_path.read_text())
        require(launch["schema_version"] == manifest["schema_version"] == 1 and
                launch["session_id"] == manifest["session_id"] == SESSION and
                launch["scope"] == manifest["scope"] == SCOPE, "scope binding")
        require(launch["enabled"] is True, "launch disabled")
        require(Path(__file__).resolve() == control / PREFIX / "generate.py", "running control script")
        for key, name in (("script_sha256", "generate.py"), ("manifest_sha256", "manifest.json"),
                          ("workflow_sha256", "prepared-workflow.yml")):
            require(launch[key] == digest(control / PREFIX / name), "launch pin: " + name)
        require(digest(control / WORKFLOW) == launch["workflow_sha256"], "active workflow bytes")
        require(launch["historical_head"] == HISTORICAL and manifest["resource_policy"] == POLICY,
                "historical and resource pins")
        require([m["module"] for m in manifest["sources"]] == NAMES, "exact dependency scope")
        require(set(manifest["allowed_axioms"]) == ALLOWED_AXIOMS, "allowed axiom policy")
        require({m["module"]: m["sha256"] for m in manifest["sources"]} == CORE_SOURCE_PINS,
                "all three common dependency source pins are immutable")
        require(manifest["packet_index"] == launch["packet_index"] == 678 and
                manifest["phase"] == launch["phase"] == "untrusted_generation" and
                manifest["generator_commit"] == launch["generator_commit"] == GENERATOR_COMMIT,
                "one exact claimed generation packet")
        require(manifest["generation_policy"] ==
                {"chunk_fuel": 32, "max_segments": 256, "terminal_cursor": [[], 0]},
                "fixed full-cursor generation policy")
        claim_pin = manifest["claim"]
        require(claim_pin["commit"] == CLAIM_COMMIT and claim_pin["sha256"] == CLAIM_SHA
                and launch["claim_sha256"] == CLAIM_SHA, "immutable row claim")
        require(claim_pin["repo_path"] == CLAIM_PATH, "claim path")
        retain(control, head, CLAIM_PATH, claim_pin)
        claim = json.loads((control / CLAIM_PATH).read_text())
        require(claim["session"] == SESSION and claim["scope"] == SCOPE and
                claim["packet_index"] == 678 and claim["row"] == manifest["row"] and
                claim["row"]["mode"] == "sixHoles" and claim["row"]["base"] == 3593 and
                claim["row"]["original_index"] == 8 and claim["row"]["certificate"] == ROW_CERT and
                claim["row"]["id"] == "sixHoles-8-3593", "exact original row and certificate")
        references = manifest["reference_sources"]
        require(len(references) == 1, "only the original uncompiled row reference")
        reference = references[0]
        require(reference["repo_path"] == claim["source_path"] ==
                "lemmas/E1052H3Ced9/remaining/CellSixHoles3593.lean" and
                reference["origin_commit"] == claim["source_commit"] ==
                "61fa3e91347285df3e135ed9ecc204f34b9a0f56" and
                reference["git_blob"] == claim["source_git_blob"] and
                reference["sha256"] == claim["source_sha256"], "original row reference pins")
        retain(control, head, reference["repo_path"], reference)
        receipt["row"] = claim["row"]
        receipt["original_row_reference"] = reference
        receipt["claim_commit"] = CLAIM_COMMIT
        for name, want, blob in [
            ("check.py", CHECK_SHA, "d5f8f25e821c6225e2a3379e588ad8435e5df567"),
            ("install-lean.sh", INSTALL_SHA, "636cd5f1b690bb05ae3101267c1e0cb1a4545282")]:
            value = retain(historical, HISTORICAL, TRUSTED_PREFIX + "/" + name,
                           archive_group="historical")
            require(value["sha256"] == want and value["git_blob"] == blob, "trusted helper pin")
        check_path = historical / TRUSTED_PREFIX / "check.py"
        spec = importlib.util.spec_from_file_location("frozen_segment_generator_support_9464", check_path)
        trusted = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(trusted)
        require(trusted.ALLOWED_AXIOMS == ALLOWED_AXIOMS, "trusted axiom policy")
        trusted.LEAN_HEAP_MIB, trusted.RSS_LIMIT_MIB = 2800, 3500
        trusted.RESOURCE_POLICY, trusted.SESSION = POLICY, SESSION
        require(not work.exists(), "native directory must be fresh")
        work.mkdir()
        staged = []
        for item in manifest["sources"]:
            require(item["stage_path"] == item["module"].replace(".", "/") + ".lean",
                    "source module path")
            retain(control, head, item["repo_path"], item)
            source = control / item["repo_path"]
            body = trusted.clean_comments(source.read_text())
            require(not FORBIDDEN.search(body), "forbidden source construct: " + item["module"])
            imports = re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", body, re.M)
            require(body.count("import ") == len(imports) and imports == item["imports"],
                    "exact imports: " + item["module"])
            require(all(x in staged or x == "Init" or x.startswith("Init.") for x in imports),
                    "only Init and preceding proof modules")
            dest = work / item["stage_path"]
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, dest)
            require(info(dest) == {k: item[k] for k in ("bytes", "sha256", "git_blob")},
                    "staged source bytes")
            staged.append(item["module"])
        require({p["stage_path"]: p["sha256"] for p in manifest["programs"]} == PROGRAM_PINS,
                "exact generation program pins")
        for item in manifest["programs"]:
            require(item["repo_path"] == PACKET + "/generation/" + item["stage_path"] and
                    item["origin_commit"] == GENERATOR_COMMIT, "generation program origin")
            retain(control, head, item["repo_path"], item)
            dest = work / item["stage_path"]
            shutil.copyfile(control / item["repo_path"], dest)
            require(info(dest) == {k: item[k] for k in ("bytes", "sha256", "git_blob")},
                    "staged generation program bytes")
        generator_body = trusted.clean_comments((work / "GenerateRow678.lean").read_text())
        require(not FORBIDDEN.search(generator_body), "forbidden generator construct")
        require(re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", generator_body, re.M) ==
                ["lemmas.H3SegmentedF2f3.Adapter"], "generator dependency")
        contract = manifest["independent_contract_reference"]
        require(contract["repo_path"] == PACKET + "/review/Row678Contract.lean" and
                contract["sha256"] == CONTRACT_SHA and
                contract["origin_commit"] == GENERATOR_COMMIT,
                "immutable independent literal contract reference")
        retain(control, head, contract["repo_path"], contract)
        receipt["inputs_before"] = [{"checkout": "control" if root == control else "historical",
                                    "path": rel, **value} for root, _, rel, value in tracked]
        receipt["upstream_reference"] = manifest["upstream_reference"]
        receipt["mathlib_loaded"] = False
        receipt["independent_contract_reference"] = contract
        receipt["generator_commit"] = GENERATOR_COMMIT
        receipt["generation_policy"] = manifest["generation_policy"]
        receipt["additional_claimed_scopes"] = manifest["additional_claimed_scopes"]
        save(out / "receipt.json", receipt)
        trusted.host_environment(out)
        preflight = """import ast, importlib.util, json, sys
from pathlib import Path
source = Path("generate_modules.py")
ast.parse(source.read_text())
spec = importlib.util.spec_from_file_location("row678_emitter_preflight", source)
emitter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(emitter)
Path("preflight-invalid.json").write_text("{}\\n")
sys.argv = ["generate_modules.py", "--input", "preflight-invalid.json",
            "--output-root", "preflight-output", "--manifest", "preflight-manifest.json"]
try:
    emitter.main()
except ValueError as error:
    if str(error) != "Unexpected generator schema":
        raise
else:
    raise RuntimeError("Emitter accepted malformed witness data")
if Path("preflight-output").exists() or Path("preflight-manifest.json").exists():
    raise RuntimeError("Malformed input produced outputs")
print("ROW678_GENERATOR_PREFLIGHT_OK")
"""
        stdout, stderr = command("emitter-preflight", ["python3", "-I", "-c", preflight], work)
        require(stdout.read_text().strip() == "ROW678_GENERATOR_PREFLIGHT_OK" and
                stderr.read_bytes() == b"", "emitter syntax and malformed-input preflight")
        receipt["emitter_preflight"] = {"syntax_parse": True, "malformed_schema_rejected": True,
                                        "no_output_on_rejection": True}
        command("install-lean", ["bash", str(historical / TRUSTED_PREFIX / "install-lean.sh")], out.parent)
        bindir = Path(os.environ["RUNNER_TEMP"]) / "ced9-lean/lean-4.33.1-linux/bin"
        os.environ["PATH"] = str(bindir) + os.pathsep + os.environ["PATH"]
        binaries = {n: digest(bindir / n) for n in ("lean", "leanchecker")}
        toolchain = json.loads((out / "toolchain.json").read_text())
        version_out, version_err = command("lean-version", ["lean", "--version"], work)
        version = version_out.read_text().strip()
        require(version_err.read_bytes() == b"" and "version 4.33.1," in version and
                LEAN_COMMIT in version, "actual compiler version")
        require(toolchain["verified_archive_sha256"] == ARCHIVE_SHA and
                toolchain["lean_version"] == version and toolchain["binary_sha256"] == binaries,
                "authenticated official toolchain receipt")
        receipt["toolchain"] = {"lean_version": version, "archive_sha256": ARCHIVE_SHA,
                                "binary_sha256": binaries}
        for name in NAMES:
            rel = name.replace(".", "/")
            record = {"verified": False, "source_sha256": digest(work / (rel + ".lean"))}
            receipt["modules"][name] = record
            try:
                require(not (work / (rel + ".olean")).exists(), "fresh native object")
                stdout, stderr = command(name + ".compile",
                    ["lean", *COMPILE_FLAGS, "-o", rel + ".olean", rel + ".lean"], work)
                require(stderr.read_bytes() == b"", "compiler stderr: " + name)
                messages = [json.loads(line) for line in stdout.read_text().splitlines() if line.strip()]
                require(all(x.get("severity") == "information" for x in messages),
                        "non-information compiler diagnostic: " + name)
                stdout, stderr = command(name + ".kernel", ["leanchecker", "-v", name], work)
                require(re.search(r"\breplaying " + re.escape(name) + r"(?:\s|$)",
                                  stdout.read_text() + stderr.read_text()) is not None,
                        "missing independent replay marker: " + name)
                require((work / (rel + ".olean")).is_file(), "missing compiled object")
                record["verified"] = True
            finally:
                record["native_files"] = {
                    str(p.relative_to(work)): info(p) for p in
                    sorted((work / rel).parent.glob(Path(rel).name + ".*")) if p.is_file()}
                save(out / "modules" / (name + ".json"), record)
                save(out / "receipt.json", receipt)
        require(all(receipt["modules"][n]["verified"] for n in NAMES),
                "all common dependencies compiled and independently replayed")
        command("generate-cursors", ["lean", *COMPILE_FLAGS, "--run", "GenerateRow678.lean"], work)
        cursor_path = work / "row678-cursors.json"
        require(cursor_path.is_file() and not cursor_path.is_symlink() and
                cursor_path.stat().st_size <= 32 * 1024 * 1024, "bounded cursor JSON output")
        data = json.loads(cursor_path.read_text())
        require(type(data) is dict and data["session_id"] == SESSION and
                (data["row"], data["w"], data["e"], data["mode"], data["position"]) ==
                (678, 3593, 53, "sixHoles", 8) and data["packed"] == int(ROW_CERT, 16) and
                data["cutoff"] == 2 ** (int(ROW_CERT, 16) % 128) and
                data["chunk_fuel"] == 32 and data["max_segments"] == 256,
                "generator exact row and resource-independent policy")
        count = data["segments"]
        require(type(count) is int and 1 <= count <= 256 and
                type(data["cursors"]) is list and len(data["cursors"]) == count + 1 and
                data["cursors"][-1] == [[], 0], "complete bounded terminal full cursor")
        command("emit-sources",
                ["python3", "-I", "generate_modules.py", "--input", "row678-cursors.json",
                 "--output-root", "generated", "--manifest", "row678-generated-manifest.json"], work)
        emitted = json.loads((work / "row678-generated-manifest.json").read_text())
        require(emitted["verified"] is False and emitted["stock_verdict"] is None and
                emitted["session_id"] == SESSION and emitted["row"] == 678 and
                emitted["chunk_fuel"] == 32 and emitted["max_segments"] == 256 and
                emitted["segments"] == count and emitted["cursor_count"] == count + 1 and
                emitted["input_sha256"] == digest(cursor_path) and
                emitted["input_bytes"] == cursor_path.stat().st_size,
                "emitted untrusted manifest binding")
        expected_names = ["Cursors"] + ["Segment%03d" % i for i in range(count)] + ["Final"]
        expected_paths = [GENERATED_DIR + "/" + name + ".lean" for name in expected_names]
        expected_modules = [GENERATED_MODULE + "." + name for name in expected_names]
        require([s["path"] for s in emitted["sources"]] == expected_paths and
                [s["module"] for s in emitted["sources"]] == expected_modules,
                "complete ordered generated module scope")
        actual_paths = sorted(str(p.relative_to(work / "generated")) for p in
                              (work / "generated").rglob("*") if p.is_file())
        require(actual_paths == sorted(expected_paths), "no missing or additional generated source")
        generated_records = []
        for source in emitted["sources"]:
            path = work / "generated" / source["path"]
            require(not path.is_symlink() and path.resolve().is_relative_to(work / "generated"),
                    "regular contained generated source")
            record = info(path)
            require(record == {k: source[k] for k in ("bytes", "sha256", "git_blob")},
                    "emitted source digest independently checked")
            require(not FORBIDDEN.search(trusted.clean_comments(path.read_text())),
                    "forbidden emitted proof construct")
            dest = out / "generated" / source["path"]
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, dest)
            require(info(dest) == record, "preserved generated source bytes")
            generated_records.append({"module": source["module"], "path": source["path"],
                                      "repo_path": "lemmas/" + source["path"], **record})
        for name in ("row678-cursors.json", "row678-generated-manifest.json"):
            shutil.copyfile(work / name, out / name)
            require(info(work / name) == info(out / name), "preserved generation data")
        output_manifest = {
            "schema_version": 1, "session_id": SESSION, "scope": SCOPE,
            "phase": "untrusted_generation", "packet_index": 678,
            "generator_commit": GENERATOR_COMMIT, "control_head": head,
            "chunk_fuel": 32, "max_segments": 256, "segments": count,
            "cursor_count": count + 1, "terminal_cursor": [[], 0],
            "cursor_data": info(cursor_path),
            "emitter_manifest": info(work / "row678-generated-manifest.json"),
            "sources": generated_records, "generated_proofs_verified": False,
            "row_accepted": False, "accepted_packet_indices": [], "whole_H3_proved": False,
            "stock_verdict": None,
            "next_step": "Commit exact generated source bytes, then separately compile and replay every source plus the literal contract."
        }
        save(out / "generated-output-manifest.json", output_manifest)
        receipt["generated_output"] = output_manifest
        require({n: digest(bindir / n) for n in binaries} == binaries, "toolchain bytes changed")
        receipt["success"] = True
    except BaseException as error:
        receipt["success"] = False
        receipt["error"] = repr(error)
        (out / "exception.txt").write_text(traceback.format_exc())
    finally:
        try:
            after = [{"checkout": "control" if root == control else "historical", "path": rel,
                      **committed(root, head, rel, value)} for root, head, rel, value in tracked]
            receipt["inputs_after"] = after
            if "inputs_before" in receipt:
                require(after == receipt["inputs_before"], "input changed during verification")
            if work.exists():
                for name in ("row678-cursors.json", "row678-generated-manifest.json"):
                    path = work / name
                    if path.is_file() and not path.is_symlink():
                        shutil.copyfile(path, out / name)
                generated = work / "generated"
                if generated.is_dir() and not generated.is_symlink():
                    for path in sorted(generated.rglob("*.lean")):
                        require(path.is_file() and not path.is_symlink() and
                                path.resolve().is_relative_to(generated),
                                "regular contained generated output in failure archive")
                        dest = out / "generated" / path.relative_to(generated)
                        dest.parent.mkdir(parents=True, exist_ok=True)
                        shutil.copyfile(path, dest)
                receipt["native_files"] = {
                    str(p.relative_to(work)): info(p) for p in sorted(work.rglob("*")) if p.is_file()}
                for item in manifest["sources"] if "manifest" in locals() else []:
                    require(info(work / item["stage_path"]) ==
                            {k: item[k] for k in ("bytes", "sha256", "git_blob")}, "staged source changed")
                for item in manifest["programs"] if "manifest" in locals() else []:
                    require(info(work / item["stage_path"]) ==
                            {k: item[k] for k in ("bytes", "sha256", "git_blob")},
                            "staged generation program changed")
        except BaseException as error:
            receipt["success"] = False
            receipt["final_input_error"] = repr(error)
        receipt["row_accepted"] = False
        receipt["accepted_packet_indices"] = []
        receipt["generated_proofs_verified"] = False
        receipt["finished_utc"] = dt.datetime.now(dt.timezone.utc).isoformat()
        save(out / "receipt.json", receipt)
        print(json.dumps({"scope": SCOPE, "success": receipt["success"], "packet_index": 678,
                          "row_accepted": receipt["row_accepted"],
                          "verified_modules": [n for n, r in receipt["modules"].items() if r["verified"]],
                          "error": receipt.get("error"), "final_input_error": receipt.get("final_input_error")}),
              flush=True)
    return 0 if receipt["success"] else 1

if __name__ == "__main__":
    sys.exit(main())
