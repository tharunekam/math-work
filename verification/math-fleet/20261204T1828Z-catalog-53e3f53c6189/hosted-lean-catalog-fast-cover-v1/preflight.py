#!/usr/bin/env python3
"""Preparation checks only. This script neither compiles Lean nor issues a verdict."""
from __future__ import annotations
import ast
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import yaml

ROOT = Path(__file__).resolve().parent
def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def need(ok, message):
    if not ok:
        raise ValueError(message)
def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def main():
    request = json.loads((ROOT / "helper-request.json").read_text())
    generation = json.loads((ROOT / "generated/GENERATION.json").read_text())
    archive = ROOT / "archive.tar.gz"
    need(archive.stat().st_size == request["generation"]["archive_bytes"], "archive size")
    need(sha(archive) == request["generation"]["archive_sha256"], "archive SHA256")
    need(sha(ROOT / "build_certificate.py") == request["generation"]["generator_sha256"], "generator SHA256")
    input_module = request["generation"]["required_generated_module"]
    emitted = ROOT / "generated/CatalogInput35.lean"
    need(emitted.stat().st_size == input_module["bytes"] and sha(emitted) == input_module["sha256"], "generated input identity")
    need(generation["files"]["CatalogInput35.lean"] == {"bytes": input_module["bytes"], "sha256": input_module["sha256"]}, "generation input entry")
    need(generation["archive_sha256"] == request["generation"]["archive_sha256"] and generation["positive_monotone_replay_passed"] is True and generation["all_entry_roundtrips_passed"] is True and generation["kernel_checked"] is False, "generation status")
    shutil.copyfile(emitted, ROOT / input_module["source"])
    driver_path = ROOT / "run_hosted.py"
    ast.parse(driver_path.read_text(), filename=str(driver_path))
    ast.parse((ROOT / "build_certificate.py").read_text(), filename="build_certificate.py")
    spec = importlib.util.spec_from_file_location("fast_cover_driver_preflight", driver_path)
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    checked = driver.request(ROOT)
    need(checked == request, "driver request identity")
    need(len(request["modules"]) == 16 and request["total_theorem_count"] == 112 and request["new_theorem_count"] == 10 and request["dependency_theorem_count"] == 102, "module/report counts")
    need(request["compilation_mode"] == "fresh_source" and request["binary_dependency_reuse"] is False, "fresh compile scope")
    need(driver.COMPILE_SECONDS == 1500 and driver.AUDIT_SECONDS == 180, "compile budget")
    need(driver.MODULE_SECONDS == request["resource_policy"]["module_seconds"], "module budgets")
    inventory = []
    for module in request["modules"]:
        data = (ROOT / module["source"]).read_bytes()
        if module.get("source_blob"):
            need(git_blob(data) == module["source_blob"], "Git source blob: " + module["name"])
        inventory.append({"name": module["name"], "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(), "git_blob": git_blob(data), "theorems": len(module["declarations"]), "imports": module["imports"]})
    names = [n for module in request["modules"] for n in module["declarations"]]
    audit = driver.audit_source(request)
    need(re.findall(r"^#check (\S+)$", audit, re.M) == names, "audit check order")
    need(re.findall(r"^#print axioms (\S+)$", audit, re.M) == names, "audit report order")
    need(len(set(names)) == 112, "audit uniqueness")
    small = next(m for m in request["modules"] if m["name"] == "CornerFastCoverSmallReview")
    need(small["local_imports"] == ["CornerFastCoverOneReview"], "single-cover scheduler gate")
    shell = (ROOT / "run_hosted.sh").read_text()
    subprocess.run(["bash", "-n", str(ROOT / "run_hosted.sh")], check=True, timeout=5)
    need("--memory 6g --cpus 2" in shell and "--network none --read-only" in shell and "--cap-drop ALL" in shell, "container limits")
    need('"-j1"' in driver_path.read_text() and "Refusing to reuse an existing compiled helper" in driver_path.read_text(), "fresh Lean invocation")
    workflow = yaml.load((ROOT / "workflow.yml").read_text(), Loader=yaml.BaseLoader)
    publication = request["publication"]
    need(workflow["permissions"] == {"contents": "read"}, "workflow read-only token")
    need(workflow["on"]["push"]["branches"] == [publication["branch"]], "workflow branch")
    need(workflow["on"]["push"]["paths"] == [publication["workflow_path"], publication["remote_packet"] + "/**"], "workflow path triggers")
    job = workflow["jobs"]["helpers"]
    need(job["env"]["PACKET"] == publication["remote_packet"], "workflow packet")
    need(job["runs-on"] == "ubuntu-24.04" and job["timeout-minutes"] == "80", "workflow execution bounds")
    steps = job["steps"]
    for step in steps:
        if "uses" in step:
            need(re.fullmatch(r"actions/(?:checkout|upload-artifact)@[0-9a-f]{40}", step["uses"]) is not None, "action hash pin")
    evidence = next(s for s in steps if s["name"] == "Read this exact verification request")
    need(evidence["with"]["ref"] == "${{ github.sha }}" and evidence["with"]["persist-credentials"] == "false" and publication["remote_packet"] in evidence["with"]["sparse-checkout"], "exact source checkout")
    finalizer = next(s for s in steps if s["name"] == "Finalize a fail-closed helper receipt")
    need(finalizer["if"] == "always()" and "HELPER_RECEIPT_BASE64=" in finalizer["run"] and "MAX_RECEIPT_BYTES = 512 * 1024" in finalizer["run"], "bounded console receipt")
    python_body = finalizer["run"].split("python3 -I - <<'PY'\n", 1)[1].rsplit("\nPY", 1)[0]
    ast.parse(python_body, filename="workflow-finalizer.py")
    uploader = steps[-1]
    need(uploader["if"] == "always()" and uploader["with"]["if-no-files-found"] == "error" and uploader["with"]["name"].startswith("c3333-catalog-fast-cover-"), "always upload diagnostics")
    provenance = json.loads((ROOT / "source-provenance.json").read_text())
    with tarfile.open(archive, "r:gz") as tf:
        cnf = tf.extractfile("catalog-proof.cnf").read()
    need(len(cnf) == 722828 and hashlib.sha256(cnf).hexdigest() == "7d5c1d906c5c7a182821534c47fc328ffa2ba27d4eaa4f2d187df9b41cf47839", "CNF member identity")
    lines = cnf.decode().splitlines()
    need(lines[0] == "p cnf 2308 56519" and len(lines) == 56520, "CNF header")
    slots = [(r,c,a,b) for r in range(33) for c in range(33) for a in range(2) for b in range(2) if r < 17 and c < 17 and (r+2*a < 17 or c+2*b < 17)]
    need(len(slots) == 1152, "full-footprint catalog length")
    def shape(t):
        r,c,a,b = t
        return {(r+2*a,c+j) for j in range(3)} | {(r+i,c+2*b) for i in range(3)}
    shapes = [shape(t) for t in slots]
    row_checks = []
    for row in provenance["rows"]:
        i,w = row["index_zero_based"],row["witness"]
        actual = list(map(int, lines[i+1].split()))
        need(actual[-1] == 0 and actual[:-1] == row["literals"], "actual signed literals")
        tag,a,b = w%4,(w//4)%2048,(w//8192)%2048
        if tag == 0:
            need(a < 289, "cover bound")
            p = (a//17,a%17)
            clause = [j+1 for j,t in enumerate(shapes) if p in t]+[1153+a]
        elif tag == 1:
            need(a < 1152 and b < 1152 and a != b and shapes[a] & shapes[b], "full-footprint conflict")
            clause = [-(a+1),-(b+1)]
        elif tag == 2:
            need(a < 1152 and b < 289 and (b//17,b%17) in shapes[a], "tile-hole incidence")
            clause = [-(a+1),-(1153+b)]
        else:
            raise ValueError("invalid primitive tag")
        need(set(clause) <= set(actual[:-1]), "signed primitive inclusion")
        row_checks.append({"row_one_based":i+1,"witness":w,"tag":tag,"signed_clause_inclusion_passed":True})
    need(len(row_checks) == 6 and sum(r["tag"] == 0 for r in row_checks) == 4, "pilot row count")
    control_paths = ["run_hosted.py","run_hosted.sh","helper-request.json","source-provenance.json","build_certificate.py","workflow.yml","reference/pinned-statement.lean","reference/lake-manifest.json","README.md","preflight.py"]
    receipt = {"kind":"hosted_fast_cover_packet_preflight","created_utc":datetime.now(timezone.utc).isoformat(),"all_preflight_checks_passed":True,"source_policy_passed":True,"driver_request_consistency_passed":True,"exact_source_hashes_sizes_and_git_blobs_passed":True,"import_topology_passed":True,"audit_inventory_passed":True,"workflow_yaml_and_embedded_python_passed":True,"shell_syntax_passed":True,"fresh_compilation_policy_passed":True,"bounded_scheduler_and_single_cover_gate_passed":True,"archive_and_regenerated_input_identity_passed":True,"actual_six_row_witness_review_passed":True,"module_count":16,"theorem_count":112,"new_theorem_count":10,"dependency_theorem_count":102,"compilation_mode":"fresh_source","binary_dependency_reuse":False,"expected_audit_source_sha256":hashlib.sha256(audit.encode()).hexdigest(),"modules":inventory,"row_checks":row_checks,"controls":[{"path":p,"bytes":(ROOT/p).stat().st_size,"sha256":sha(ROOT/p),"git_blob":git_blob((ROOT/p).read_bytes())} for p in control_paths],"new_lean_modules_compiled":False,"hosted_job_started":False,"official_checked":False,"full_root_accepted":False,"publication_ready":False,"scope":"Executed preparation, exact-input and static policy checks only; no Lean acceptance is claimed."}
    (ROOT / "preflight-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps({k:v for k,v in receipt.items() if k not in ("modules","controls")},indent=2))
if __name__ == "__main__":
    main()
