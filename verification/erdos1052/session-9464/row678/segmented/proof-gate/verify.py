#!/usr/bin/env python3
"""Verify committed full-cursor segment proofs for exact original H3 row678."""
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
PREFIX = "verification/erdos1052/session-9464/row678/segmented/proof-gate"
CLAIM_PATH = "verification/erdos1052/session-9464/row678/claim.json"
ROW_MODULE = "E1052Session9464.Row678.Segmented"
TEMPLATE_PATH = "verification/erdos1052/session-9464/row678/segmented/review/Row678Contract.lean"
TEMPLATE_SHA = "3666d77c7e95f93ad6a507b9b3caa6dd63aaa375c39ab25f58da871bfdfb43e0"
DEPENDENCY_SOURCE_COMMIT = "c503ad715c581280379e25beb50f8b550babb3c8"
WORKFLOW = ".github/workflows/e1052-row678-segmented-proof-9464.yml"
HISTORICAL = "8bb9f8242ea40b4aad37bc471d86e4b1268202b0"
TRUSTED_PREFIX = "verification/erdos1052/session-f2f3/h3-grid/resource-batch"
CHECK_SHA = "7c785c19e36176fd8d4bc61138116e173bbfe96707aea4a4ed026d60dea3b478"
INSTALL_SHA = "0242d7bc6b834fedfbe0b177070793f0fb253065e2cecae06e08bfe03ca3b130"
CLAIM_COMMIT = "86482ed4a58dd5f1f0e4da50f2a71788e78d0373"
CLAIM_SHA = "aa4f73aced340f1f4a08f3ff0bd2a2b57a831da543a7793d116a52b2cd168c80"
ROW_CERT = "0x1dae03eb1d75ba03bd7df6a13ad75ed1d75f5bdbebabed75bdf5d5bafeab18e3aeada75dfbdbdef5ffff501baf77eb751d77ef7add7bd6d6fef68000ffa8edadf575d776bebbebebaf5689cff5d4060fb5d6ded5ebab6ffabebdf5a00f76bbdaf7aeae8eb68dff7fffaf5776fbedebbbddef7d5ff6a3ae8ed7db6bef56ed39"
PROVED_GENERIC = {
    "PureNumericDefault": "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c",
    "lemmas.H3ResidualF2f3.Composition": "ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b",
    "lemmas.H3SegmentedF2f3.Adapter": "3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f"
}
DEPENDENCY_AXIOMS = [
    "H3ResidualF2f3." + name for name in (
        "residual_singleton", "child_splice", "decode_succ", "advance_preserves_residual",
        "compose_segments", "decode_of_advance", "decode_of_segment_and_residual",
        "run_of_residual", "run_of_advance", "test_of_residual", "test_of_advance")
] + [
    "H3SegmentedF2f3." + name for name in (
        "cachedAdvance_eq", "checkSegment_sound", "checkSegment_preserves_residual")
]
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ARCHIVE_SHA = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
def expected_names(count):
    return list(PROVED_GENERIC) + [ROW_MODULE + ".Cursors"] + [
        ROW_MODULE + f".Segment{i:03d}" for i in range(count)
    ] + [ROW_MODULE + ".Final", ROW_MODULE + ".Contract"]

def expected_axioms(count):
    return DEPENDENCY_AXIOMS + [
        ROW_MODULE + ".initial", ROW_MODULE + ".cutoff_exact"
    ] + [ROW_MODULE + f".segment{i:03d}" for i in range(count)] + [
        ROW_MODULE + "." + name for name in (
            "residual_closed", "position", "accepted", "closed")
    ] + [
        "E1052Session9464.Row678.SegmentedReview." + name for name in (
            "position_exact", "accepted_exact", "closed_exact")
    ]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
POLICY = {"lean_heap_mib": 2800, "rss_limit_mib": 3500, "rss_poll_seconds": 0.05,
          "lean_num_threads": 1, "command_timeout_seconds": 300,
          "job_budget_seconds": 1000, "host_headroom_mib": 512}
COMPILE_FLAGS = ["--trust=0", "-j1", "-M2800", "-s65536", "--json",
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
               "proof_method": "original_full_cursor_segments",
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
                    ("verify.py", "manifest.json", "Contract.lean", "launch.json", "prepared-workflow.yml")]:
            retain(control, head, rel)
        retain(control, head, WORKFLOW)
        launch, manifest = json.loads(launch_path.read_text()), json.loads(manifest_path.read_text())
        require(launch["schema_version"] == manifest["schema_version"] == 1 and
                launch["session_id"] == manifest["session_id"] == SESSION and
                launch["scope"] == manifest["scope"] == SCOPE, "scope binding")
        require(launch["enabled"] is True, "launch disabled")
        require(Path(__file__).resolve() == control / PREFIX / "verify.py", "running control script")
        for key, name in (("script_sha256", "verify.py"), ("manifest_sha256", "manifest.json"),
                          ("contract_sha256", "Contract.lean"), ("workflow_sha256", "prepared-workflow.yml")):
            require(launch[key] == digest(control / PREFIX / name), "launch pin: " + name)
        require(digest(control / WORKFLOW) == launch["workflow_sha256"], "active workflow bytes")
        require(launch["historical_head"] == HISTORICAL and manifest["resource_policy"] == POLICY,
                "historical and resource pins")
        count = manifest["segment_count"]
        require(type(count) is int and 1 <= count <= 256, "fixed segment count bound")
        NAMES, AXIOM_NAMES = expected_names(count), expected_axioms(count)
        require(len(AXIOM_NAMES) == count + 23 and
                manifest["axiom_targets"] == AXIOM_NAMES, "complete exact named axiom targets")
        require([m["module"] for m in manifest["sources"]] == NAMES[:-1], "exact module scope")
        require(manifest["contract"]["module"] == NAMES[-1] and
                manifest["contract"]["stage_path"] == NAMES[-1].replace(".", "/") + ".lean" and
                manifest["contract"]["sha256"] == launch["contract_sha256"], "contract binding")
        require(set(manifest["allowed_axioms"]) == ALLOWED_AXIOMS, "allowed axiom policy")
        require({m["module"]: m["sha256"] for m in manifest["sources"][:3]} == PROVED_GENERIC,
                "all three proved dependency source pins are immutable")
        require(manifest["packet_index"] == launch["packet_index"] == 678 and
                manifest["proved_dependency_source_commit"] == DEPENDENCY_SOURCE_COMMIT, "one exact claimed row")
        claim_pin = manifest["claim"]
        require(claim_pin["commit"] == CLAIM_COMMIT and claim_pin["sha256"] == CLAIM_SHA
                and launch["claim_sha256"] == CLAIM_SHA, "immutable row claim")
        require(claim_pin["repo_path"] == CLAIM_PATH, "original claim path")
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
        template_pin = manifest["contract_template"]
        require(template_pin["repo_path"] == TEMPLATE_PATH and
                template_pin["sha256"] == TEMPLATE_SHA, "independent original contract template")
        retain(control, head, TEMPLATE_PATH, template_pin)
        template = (control / TEMPLATE_PATH).read_bytes()
        expected_contract = template.rstrip() + b"\n\n" + (
            "\n".join("#print axioms " + name for name in AXIOM_NAMES) + "\n").encode()
        require((control / PREFIX / "Contract.lean").read_bytes() == expected_contract,
                "literal contract template and exact named reports")
        gm_pin, witness_pin = manifest["generation_manifest"], manifest["witness"]
        for pin in (gm_pin, witness_pin):
            require(pin["repo_path"].startswith(
                "verification/erdos1052/session-9464/row678/segmented/"),
                "owned generation input path")
            retain(control, head, pin["repo_path"], pin)
        gm = json.loads((control / gm_pin["repo_path"]).read_bytes())
        require(gm["schema_version"] == 1 and gm["session_id"] == SESSION and
                gm["row"] == 678 and gm["w"] == 3593 and gm["e"] == 53 and
                gm["mode"] == "sixHoles" and gm["original_index"] == 8 and
                gm["certificate"] == ROW_CERT and gm["segments"] == count and
                gm["chunk_fuel"] == 32 and gm["max_segments"] == 256 and
                gm["verified"] is False and gm["axiom_targets"] == AXIOM_NAMES[14:-3] and
                gm["original_source_commit"] == reference["origin_commit"] and
                gm["original_source_path"] == reference["repo_path"] and
                gm["original_source_git_blob"] == reference["git_blob"] and
                gm["original_source_sha256"] == reference["sha256"],
                "exact unverified generation manifest")
        require(gm["input_bytes"] == witness_pin["bytes"] and
                gm["input_sha256"] == witness_pin["sha256"], "generation witness bytes")
        generated = manifest["sources"][3:]
        require(len(gm["sources"]) == len(generated), "complete generated module count")
        for emitted, bound in zip(gm["sources"], generated):
            require(emitted["module"] == bound["module"] and
                    emitted["path"] == bound["stage_path"] and
                    bound["repo_path"] == "lemmas/" + emitted["path"] and
                    all(emitted[key] == bound[key] for key in ("bytes", "sha256", "git_blob")),
                    "committed generated source binding")
        receipt["segment_count"] = count
        receipt["generation_manifest"] = gm_pin
        receipt["witness"] = witness_pin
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
        spec = importlib.util.spec_from_file_location("frozen_segmented_support_9464", check_path)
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
        contract = control / PREFIX / "Contract.lean"
        require(not FORBIDDEN.search(trusted.clean_comments(contract.read_text())),
                "forbidden contract construct")
        contract_body = trusted.clean_comments(contract.read_text())
        require(re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", contract_body, re.M) ==
                [ROW_MODULE + ".Final"], "only the exact final module in contract")
        contract_destination = work / manifest["contract"]["stage_path"]
        contract_destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(contract, contract_destination)
        require(info(contract_destination) ==
                {key: manifest["contract"][key] for key in ("bytes", "sha256", "git_blob")},
                "staged independent contract")
        receipt["inputs_before"] = [{"checkout": "control" if root == control else "historical",
                                    "path": rel, **value} for root, _, rel, value in tracked]
        receipt["upstream_reference"] = manifest["upstream_reference"]
        receipt["mathlib_loaded"] = False
        receipt["contract"] = manifest["contract"]
        receipt["additional_claimed_scopes"] = manifest["additional_claimed_scopes"]
        save(out / "receipt.json", receipt)
        trusted.host_environment(out)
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
                if name == NAMES[-1]:
                    record["axioms"] = trusted.axiom_reports(stdout, AXIOM_NAMES)
                    receipt["axioms"] = record["axioms"]
                else:
                    require(stdout.read_bytes() == b"", "ordinary compiler output: " + name)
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
        require({n: digest(bindir / n) for n in binaries} == binaries, "toolchain bytes changed")
        require(all(receipt["modules"][n]["verified"] for n in NAMES), "complete native verification")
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
                receipt["native_files"] = {
                    str(p.relative_to(work)): info(p) for p in sorted(work.rglob("*")) if p.is_file()}
                for item in manifest["sources"] if "manifest" in locals() else []:
                    require(info(work / item["stage_path"]) ==
                            {k: item[k] for k in ("bytes", "sha256", "git_blob")}, "staged source changed")
                require(digest(work / manifest["contract"]["stage_path"]) ==
                        digest(control / PREFIX / "Contract.lean"), "staged contract changed")
        except BaseException as error:
            receipt["success"] = False
            receipt["final_input_error"] = repr(error)
        receipt["row_accepted"] = receipt["success"]
        receipt["accepted_packet_indices"] = [678] if receipt["success"] else []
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
