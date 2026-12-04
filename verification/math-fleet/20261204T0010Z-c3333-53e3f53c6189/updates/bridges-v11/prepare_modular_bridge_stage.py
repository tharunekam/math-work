#!/usr/bin/env python3
"""Plan the faithful 18-module full bridge. Materialize only after genuine post-12 success."""
import argparse
import ast
import hashlib
import importlib.util
import json
import math
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
BASE = ROOT / "hosted-lean-bridges-v8"
SPLIT = ROOT / "c3333-pattern-modular-v1"
DIAG = ROOT / "hosted-lean-pattern-post12-v1"
DEST = ROOT / "hosted-lean-bridges-v9"
RUN = 47302215644
COMMIT = "321e000a60b88542c8bc4ea23539cc860f6d9756"
V8_RUN = 47299524934
V8_RAW = "e230711061973c2e2da6a110687f53b4fb8adf89d335e0c1dbd120d1d242f6e4"
BASE_MANIFEST = "d648cb52642fe9635f747f6f4da73be93dcec0802aa4d8f4bf2015379eb06255"
DIAG_MANIFEST = "10662fc0d458379a32efd26fb21136022afb74127910ca685d8e2200d4cf9a29"
SPLIT_INVENTORY = "8a98f6cfa7a67e4effc19ef81e571a3c66bb62a75cc93d1461cafa3f6bd7ead2"
ALLOWED = {"propext","Classical.choice","Quot.sound"}
NAMESPACE = "Packing35.PatternNormalizationReview"


def read(path):
    return json.loads(path.read_bytes())


def sha(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value,indent=2)+"\n")


def verify_packet_files(folder, pin):
    manifest = (folder / "MANIFEST.json").read_bytes()
    assert sha(manifest) == pin
    expected = set()
    for row in json.loads(manifest)["files"]:
        rel = Path(row["path"])
        assert not rel.is_absolute() and ".." not in rel.parts and row["path"] not in expected
        file = folder / rel
        assert file.is_file() and not file.is_symlink()
        data = file.read_bytes()
        assert len(data) == row["bytes"] and sha(data) == row["sha256"]
        expected.add(row["path"])
    actual = {str(f.relative_to(folder)) for f in folder.rglob("*") if f.is_file()}
    assert actual == expected | {"MANIFEST.json"}


def driver_at(folder):
    spec = importlib.util.spec_from_file_location("offline_modular_stage_driver",folder/"run_hosted.py")
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    return driver


def plan():
    verify_packet_files(BASE, BASE_MANIFEST)
    verify_packet_files(DIAG, DIAG_MANIFEST)
    assert sha((SPLIT/"inventory.json").read_bytes()) == SPLIT_INVENTORY
    req = driver_at(BASE).request(BASE)
    obs = ROOT/"bridge-observations"/str(V8_RUN)
    raw = (obs/"recovered/research-helper-receipt.json").read_bytes()
    failed, verified = json.loads(raw),read(obs/"artifact-integrity.json")
    assert sha(raw) == V8_RAW == verified["raw_receipt_sha256"] and verified["integrity_passed"]
    assert failed["request_sha256"] == sha((BASE/"helper-request.json").read_bytes()) and failed["helper_check_passed"] is False
    orig = req["modules"]
    assert failed["diagnostic_failed_modules"] == ["PatternNormalization35Review"] and failed["observed_axiom_report_count"] == 165
    assert verified["audit_scope"] == "successful_modules_only" and verified["axiom_report_count"] == 165
    for m,row in zip(orig[:-1],failed["compile_ledger"]["modules"][:-1],strict=True):
        assert row["kernel_compile_success"] and row["exit_code"] == 0 and row["source_sha256"] == m["sha256"]
    prior_names = [n for m in orig for n in m["declarations"]]
    assert set(prior_names[:-26]) == set(failed["axioms"]) and all(set(ax) <= ALLOWED for ax in failed["axioms"].values())
    inventory = read(SPLIT/"inventory.json")
    original_body = (BASE/orig[-1]["source"]).read_bytes()
    assert sha(original_body) == inventory["base_source_sha256"] == "cd45b005755ffb61a1978202db826100503360cd41fc8adb7ab871d017c13265"
    namespace = ("namespace "+NAMESPACE+"\n").encode()
    body = lambda data: data.split(namespace,1)[1].split(b"#print axioms ",1)[0]
    modules = [dict(m) for m in orig[:-1]]
    for m in modules:
        m.update(source_status="accepted_in_complete_v8_dependency_audit",most_recent_successful_module_run_id=V8_RUN,
                 most_recent_successful_module_receipt_sha256=V8_RAW)
    pieces = []
    sources = {}
    for m in modules:
        sources[m["source"]] = (BASE/m["source"]).read_bytes()
    for row in inventory["modules"]:
        name = row["module"]
        local = SPLIT/"derived"/(name+".lean")
        text = local.read_bytes()
        assert sha(text) == row["sha256"] and len(text) == row["bytes"] and sha(body(text)) == row["body_sha256"]
        imports = re.findall(r"^import (\S+)$",text.decode(),re.M)
        assert imports == row["imports"] and set(imports) <= {m["name"] for m in modules}
        assert re.findall(r"^#print axioms (\w+)$",text.decode(),re.M) == row["reports"]
        names = [NAMESPACE+"."+n for n in row["reports"]]
        dest = "derived/"+name+".lean"
        modules.append(dict(name=name,source=dest,bytes=len(text),sha256=sha(text),imports=imports,
                            local_imports=imports,declarations=names,local_review_source=str(local.relative_to(ROOT)),
                            source_commit=None,local_review_inventory_sha256=SPLIT_INVENTORY,
                            source_status="original_declarations_split_into_separate_uncompiled_modules"))
        sources[dest] = text
        pieces.append(body(text))
    assert b"".join(pieces) == body(original_body)
    assert len(modules) == 18 and [len(m["declarations"]) for m in modules[-7:]] == [8,4,2,1,1,2,8]
    all_names = [n for m in modules for n in m["declarations"]]
    assert all_names == prior_names and len(set(all_names)) == 191
    return req,modules,sources


def successful_slices(receipt_pin):
    if not re.fullmatch(r"[0-9a-f]{64}",receipt_pin or ""):
        raise ValueError("Materialization requires the SHA-256 of the actual successful 7/73 receipt")
    obs = ROOT/"bridge-observations"/str(RUN)
    raw = (obs/"recovered/research-helper-receipt.json").read_bytes()
    r = json.loads(raw)
    rec,integ,ident = (read(obs/n) for n in ["recovered/receipt-readback.json","artifact-integrity.json","expected-identity.json"])
    diag = driver_at(DIAG).request(DIAG)
    modules = diag["modules"]
    names = [n for m in modules for n in m["declarations"]]
    assert r["packet_kind"] == diag["packet_kind"] == "hosted_pattern_post12" and r["packet_revision"] == diag["packet_revision"] == 1
    assert sha(raw) == receipt_pin == rec["receipt_sha256"] == integ["raw_receipt_sha256"]
    assert rec["run_id"] == integ["run_id"] == ident["run_id"] == RUN
    assert rec["job_id"] == ident["job_id"] and rec["expected_identity"] == ident and ident["workflow_path"] == diag["publication"]["workflow_path"]
    assert r["evidence_commit"] == rec["commit"] == integ["commit"] == COMMIT
    assert r["request_sha256"] == sha((DIAG/"helper-request.json").read_bytes()) == rec["input_sha256"]["request"]
    assert r["helper_check_passed"] is True and r["pinned_inputs_verified"] is True and r["axioms_allowed"] is True and r["kernel_compile_success"] is True and r["exit_code"] == 0
    assert r["pins"] == diag["pins"] and rec["passed"] and len(rec["gates"]) == 23 and all(v is True for v in rec["gates"].values())
    assert not rec["failed_gates"] and not rec["module_failures"] and integ["integrity_passed"] and integ["hosted_helper_check_passed"]
    assert integ["exact_console_receipt_matches_artifact"] and integ["compile_ledger_exactly_matches"]
    assert integ["all_source_and_stdout_stderr_hashes_match"] and integ["all_successful_olean_hashes_match"]
    assert integ["request_driver_shell_match_frozen_packet"] and integ["failed_modules"] == integ["skipped_modules"] == []
    assert r["diagnostic_audit_scope"] == integ["audit_scope"] == "all_modules"
    assert r["module_count"] == 7 and r["theorem_count"] == r["observed_axiom_report_count"] == integ["axiom_report_count"] == 73
    assert len(set(names)) == 73 and set(r["axioms"]) == set(names) and all(set(a) <= ALLOWED for a in r["axioms"].values())
    assert r["missing_axiom_reports"] == r["duplicate_axiom_reports"] == r["audit_json_parse_error_lines"] == []
    ledger = r["compile_ledger"]
    assert ledger["all_modules_compiled"] and ledger["audit"]["kernel_compile_success"] and ledger["audit"]["module"] == "A214294IndependentHelperAudit"
    assert ledger["audit_module_names"] == [m["name"] for m in modules] and ledger["audit_theorem_names"] == names
    timings = []
    for m,row in zip(modules,ledger["modules"],strict=True):
        assert row["module"] == m["name"] and row["kernel_compile_success"] is True and row["exit_code"] == 0
        assert row["stopped_for"] is None and row["compiler_errors"] == row["json_parse_error_lines"] == []
        assert row["source_sha256"] == r["source_sha256"][m["name"]] == m["sha256"] and row["olean_sha256"]
        if m in modules[3:]:
            assert row["timeout_seconds"] == 180
            timings.append(row["elapsed_seconds"])
    return dict(run_id=RUN,job_id=ident["job_id"],evidence_commit=COMMIT,receipt_sha256=receipt_pin,
                recovery_sha256=sha((obs/"recovered/receipt-readback.json").read_bytes()),
                artifact_integrity_sha256=sha((obs/"artifact-integrity.json").read_bytes()),
                artifact_sha256=integ["zip_sha256"],accepted_modules=7,accepted_reports=73,
                diagnostic_only=True,full_pattern_reports_credited=0,isolated_seconds=timings)


def materialize(parent,modules,sources,gate):
    assert not DEST.exists(), "Refusing to overwrite a staged full request"
    previous_driver = driver_at(BASE)
    # Keep every diagnostic cap at or above its successful time (rounded up)
    # and retain the existing 900-second upper bound across all Pattern pieces.
    measured = gate["isolated_seconds"]
    slices = [min(180,max(60,math.ceil(1.6*t+15))) for t in measured]
    spare = 900 - sum(slices)
    # At worst four 180-second slices leave 180 seconds for the other three.
    early = min(90,max(60,spare//4))
    final = min(120,max(30,spare//5))
    representatives = min(240,spare-early-final)
    caps = [early,representatives,*slices,final]
    assert len(caps) == 7 and all(x > 0 for x in caps) and sum(caps) <= 900
    seconds = {m["name"]:previous_driver.MODULE_SECONDS[m["name"]] for m in modules[:-7]}
    seconds.update(dict(zip([m["name"] for m in modules[-7:]],caps,strict=True)))
    r = {k:parent[k] for k in ["schema_version","target","packet_kind","research_helpers_only","pins","new_theorem_count","dependency_theorem_count",
          "total_theorem_count","missing_obligation","official_checked","full_root_accepted","publication_ready","new_modules_kernel_checked","hosted_job_started",
          "diagnostic_continuation","preserves_all_original_189_reports","additional_helper_declarations","all_191_report_names_retained"]}
    r.update(packet_revision=9,modules=modules,publication={**parent["publication"],"remote_packet":parent["publication"]["remote_packet"].replace(BASE.name,DEST.name)},
        previous_full_run=V8_RUN,previous_false_receipt_sha256=V8_RAW,successful_post12_diagnostic=gate,
        accepted_dependency_modules=11,accepted_dependency_reports=165,original_pattern_modules_pending=7,original_pattern_reports_pending=26,
        unchanged_all_191_names=True,full_pattern_module_checked=False,diagnostic_reports_added_to_full_inventory=0,
        resource_policy=dict(module_seconds=seconds,combined_pattern_cap_seconds=sum(caps),prior_pattern_cap_seconds=900,
                             global_source_seconds=1320,audit_reserve_seconds=180,global_seconds=1500,memory="6g",cpus=2))
    driver = (BASE/"run_hosted.py").read_text()
    lines = driver.splitlines(keepends=True)
    assignments = {"MODULE_HASHES":{m["name"]:m["sha256"] for m in modules},"MODULE_IMPORTS":{m["name"]:m["imports"] for m in modules},
                   "MODULE_SECONDS":seconds,"PACKET_REVISION":9}
    replacements = {}
    for node in ast.parse(driver).body:
        if isinstance(node,ast.Assign) and isinstance(node.targets[0],ast.Name) and node.targets[0].id in assignments:
            key = node.targets[0].id
            replacements["".join(lines[node.lineno-1:node.end_lineno])] = key+" = "+json.dumps(assignments[key],indent=4)+"\n"
    replacements.update({"Expected the isolated hosted bridge v8 request":"Expected the isolated hosted bridge v9 request",
        "The prior successful V4 receipt applies only to its exact previous sources; all twelve modules and all 191 reports must pass again in this job.":
        "All eighteen exact modules and all 191 original-namespace reports must pass in this full request. The separate diagnostic contributes no original-namespace acceptance."})
    for old,new in replacements.items():
        assert driver.count(old) == 1
        driver = driver.replace(old,new,1)
    wf = (BASE/"replay.yml").read_text().replace(BASE.name,DEST.name)
    root = r["publication"]["remote_packet"]
    trigger = "      - "+root+"/derived/PatternNormalization35Review.lean\n"
    assert wf.count(trigger) == 1
    wf = wf.replace(trigger,"".join("      - "+root+"/"+m["source"]+"\n" for m in modules[-7:]))
    with TemporaryDirectory(dir=ROOT,prefix="pattern-modular-stage-") as tmp:
        out = Path(tmp)/DEST.name
        for d in ["derived","review","reference"]:
            (out/d).mkdir(parents=True)
        for name,data in sources.items():
            (out/name).write_bytes(data)
        for file in ["run_hosted.sh","reference/pinned-statement.lean","reference/lake-manifest.json"]:
            (out/file).write_bytes((BASE/file).read_bytes())
        (out/"run_hosted.py").write_text(driver)
        (out/"replay.yml").write_text(wf)
        write_json(out/"helper-request.json",r)
        staged_driver = driver_at(out)
        assert staged_driver.request(out) == r
        audit = staged_driver.audit_source(r)
        names = [n for m in parent["modules"] for n in m["declarations"]]
        assert re.findall(r"^#print axioms (\S+)$",audit,re.M) == names
        (out/"review/A214294IndependentHelperAudit.lean").write_text(audit)
        write_json(out/"review/conditional-stage.json",dict(status="UNSEALED_PENDING_INDEPENDENT_FULL_REQUEST_REVIEW",
            baseline_manifest_sha256=BASE_MANIFEST,split_inventory_sha256=SPLIT_INVENTORY,
            successful_post12=gate,full_result_observed=False,full_191_accepted=False,
            previous_eleven_sources_preserved=True,all_191_original_names_required=True))
        assert not DEST.exists()
        out.rename(DEST)
    return {"unsealed_packet":DEST.name,"required_modules":18,"required_reports":191,"pattern_seconds":caps,
            "combined_pattern_cap":sum(caps),"request_sha256":sha((DEST/"helper-request.json").read_bytes())}


def main():
    if not __debug__:
        raise RuntimeError("Run this verifier with Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--materialize",action="store_true",help="Require genuine 7/73 acceptance and stage one unsealed full request")
    parser.add_argument("--receipt-sha256",help="Pin the actual completed post12 raw receipt")
    args = parser.parse_args()
    request,modules,sources = plan()
    result = dict(status="PLAN_ONLY_NO_LAUNCH",baseline=BASE.name,split_inventory_sha256=SPLIT_INVENTORY,required_post12_run=RUN,
                  required_post12_head=COMMIT,materialization_requires_all_four_slices_and_7_73=True,
                  previous_eleven_modules=11,previous_accepted_reports=165,full_counts=[18,191],
                  seven_original_namespace_parts=[{"module":m["name"],"reports":len(m["declarations"])} for m in modules[-7:]],
                  whole_pattern_time_ceiling_seconds=900,global_source_seconds=1320,audit_reserve_seconds=180,
                  full_result_observed=False,full_target_accepted=False)
    if args.materialize:
        try:
            gate = successful_slices(args.receipt_sha256)
        except (AssertionError, FileNotFoundError, ValueError, KeyError) as exc:
            raise SystemExit("Staging held. The exact completed post12 7/73 success and verified artifact are required. "+str(exc))
        result.update(materialize(request,modules,sources,gate),status="UNSEALED_STAGED_FOR_REVIEW")
    print(json.dumps(result,indent=2))


if __name__ == "__main__":
    main()
