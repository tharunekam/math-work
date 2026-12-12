#!/usr/bin/env python3
"""Review an inactive replay proposal without executing its workflow or driver."""
from pathlib import Path, PurePosixPath
import ast
import datetime
import hashlib
import json
import re
import yaml
from jsonschema import Draft202012Validator, FormatChecker

HERE=Path(__file__).resolve().parent
WORK=HERE.parents[2]
REPO=WORK/"math-work"
PREFIX="verification/erdos1052/session-n2xr/outer61-subset"
DRAFT=REPO/PREFIX/"publication-draft"
def digest(data):
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),
        "git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
def need(value,message):
    if not value: raise ValueError(message)
raw_index=(DRAFT/"draft-file-inventory.json").read_bytes()
index=json.loads(raw_index)
need(len(index["files"])==16 and len({x["path"] for x in index["files"]})==16,"draft inventory")
for row in index["files"]:
    need(row["path"].startswith(PREFIX+"/publication-draft/"),"owned draft paths")
    actual=digest((REPO/row["path"]).read_bytes())
    need(all(actual[k]==row[k] for k in actual),"draft indexed bytes "+row["path"])
independent=json.loads((HERE/"independent-baseline.json").read_text())
need(independent["worker"]=="a90eaf9eb355db41393119c7538172b518f79de0" and independent["accepted_run"]==48911553403,"independent accepted baseline")
baseline={}
for kind,sha in [("workflow","54e73fcf365b6bec6b742355ea1a6d3bfe26d078"),("driver","c028af2eafaa208f9745221ed1fdf8073aa0e196")]:
    row=independent["files"][kind];b=row["content"].encode()
    need(row["sha"]==digest(b)["git_blob"]==sha,"baseline Git bytes")
    suffix="yml" if kind=="workflow" else "py"
    need(b==(DRAFT/"baseline"/("accepted-h3-replay-"+kind+"."+suffix)).read_bytes(),"preserved baseline bytes")
    baseline[kind]=b
receipt=(DRAFT/"baseline/accepted-h3-replay-receipt.json").read_bytes()
need(receipt==(REPO/"verification/erdos1052/session-n2xr/prime257-h3/stock-run-48911553403/archive/receipt.json").read_bytes(),"accepted baseline receipt literal identity")
base_receipt=json.loads(receipt)
need(base_receipt["worker_head"]==independent["worker"] and base_receipt["verification_mode"]=="submission_replay","accepted baseline mode")
need(base_receipt["exit_code"]==0 and base_receipt["verdict"]["verdict"]=="accepted" and base_receipt["verdict"]["ok"],"accepted baseline official receipt")
workflow=(DRAFT/"erdos1052-outer61-n2xr-publication-draft.yml").read_bytes()
driver=(DRAFT/"check-publication-replay.py").read_bytes()
need(digest(workflow)=={"bytes":9794,"sha256":"279f727e4d29a3bad783fcc0425f81eb0a941a01506ac4c1c6f8a8bb9d919d74","git_blob":"77da804a472f511460894724f0505a49cb0efe31"},"draft workflow identity")
need(digest(driver)=={"bytes":9417,"sha256":"f7929c231a40f7de7e6f51f8e0eb9c43a6b165871f53f345b6a3b47fb5428ac4","git_blob":"6860ed0107c947b0bd159e51b76d546fcb5a81bf"},"draft driver identity")
replacements=[
    ("Erdős 1052 prime127-257 H3 exact verification n2xr","Erdős 1052 outer61 subset exact verification n2xr",1),
    ("exact_h3:","exact_outer61:",1),("prime257-h3","outer61-subset",6),
    ("erdos1052-prime257-n2xr","erdos1052-outer61-n2xr",2),
    ("E1052Prime257N2xr","E1052Outer61N2xr",1),
    ("exact H3 wrapper-depth candidate","exact outer61 subset lexical candidate",1),
    ("e1052-prime257-n2xr-","e1052-outer61-n2xr-",1),
]
rebuilt=baseline["workflow"].decode()
for old,new,count in replacements:
    need(rebuilt.count(old)==count,"replacement count");rebuilt=rebuilt.replace(old,new)
need(rebuilt.encode()==workflow,"workflow only allowed label/path substitutions")
old_path="verification/erdos1052/session-n2xr/prime257-h3/candidate-manifest.json"
new_path=PREFIX+"/candidate-manifest.json"
need(baseline["driver"].count(old_path.encode())==1 and baseline["driver"].replace(old_path.encode(),new_path.encode())==driver,"driver only manifest path")
old_ast=ast.parse(baseline["driver"].decode());new_ast=ast.parse(driver.decode())
normalized=ast.parse(driver.decode().replace(new_path,old_path))
need(ast.dump(old_ast,include_attributes=False)==ast.dump(normalized,include_attributes=False),"whole normalized driver AST")
functions={}
for tree in [old_ast,new_ast]:
    funcs={n.name:ast.dump(n,include_attributes=False) for n in tree.body if isinstance(n,ast.FunctionDef)}
    if not functions:functions=funcs
    else:need(funcs==functions,"all helper ASTs unchanged")
need(set(functions)=={"digest","run","git_text","submission_snapshot","trusted_snapshot"},"five helper functions")
need(PurePosixPath("/runner/evidence/"+PREFIX+"/publication-draft/check-publication-replay.py").parents[5]==PurePosixPath("/runner/evidence"),"correct driver parents[5]")
parsed_yaml=yaml.load(workflow.decode(),Loader=yaml.BaseLoader)
need(parsed_yaml["permissions"]=={"contents":"read"},"read-only workflow permissions")
need(parsed_yaml["on"]["push"]=={"branches":["swarm/problem-Erdos1052.erdos_1052"],"paths":[new_path,".github/workflows/erdos1052-outer61-n2xr.yml"]},"owned trigger paths")
job=parsed_yaml["jobs"]["exact_outer61"]
need(job["timeout-minutes"]=="160" and job["runs-on"]=="ubuntu-24.04","job limits")
blocks=[]
for step in job["steps"]:
    if "run" in step: blocks+=re.findall(r"python3 - <<'PY'\n(.*?)\nPY(?:\n|$)",step["run"],re.S)
need(len(blocks)==3,"embedded Python count")
for block in blocks:ast.parse(block)
text=driver.decode()
essential=[
    'assert replay_keys.issubset(manifest), "submission replay fields must be supplied together"',
    'assert manifest["submission_repository"] == "tharunekam/open-math-agents"',
    'assert head == manifest["submission_commit"]',
    'assert parents == [manifest["upstream_base"]]',
    'assert tree == manifest["expected_clean_tree"]',
    'assert diff == "A\\t" + target',
    'assert proof_blob == manifest["candidate_git_blob"]',
    'assert git_text("ls-tree", "HEAD", "--", target) == "100644 blob " + proof_blob + "\\t" + target',
    'assert proof == (checker / target).read_bytes()',
    'assert proof == (evidence / manifest["candidate_path"]).read_bytes()',
    'assert (result / "submission.lean").read_bytes() == proof',
    'assert submission_before == submission_after',
    'assert inputs_before == inputs_after',
    'code = run("stock-check", ["bash","-x","tools/check.sh",target,str(verdict)],checker,env)',
    'assert code == 0, ("stock checker exit",code,v)',
    'assert v.get("ok") and v.get("verdict") == "accepted" and v.get("polarity") == "proof",v',
    'assert v.get("target") == manifest["expected_target"] and v.get("file") == target,v',
    '"verification_mode": "submission_replay"',
]
for fragment in essential:need(fragment in text,"preserved strict replay gate")
template_bytes=(DRAFT/"replay-manifest.template.json").read_bytes()
schema_bytes=(DRAFT/"replay-manifest.schema.json").read_bytes()
template,schema=json.loads(template_bytes),json.loads(schema_bytes)
initial=json.loads((REPO/PREFIX/"candidate-manifest.json").read_text())
for key,value in initial.items():
    if key not in ("upstream_base","status"):need(template[key]==value,"fixed initial source metadata preserved "+key)
need(set(template)-set(initial)=={"submission_repository","submission_commit","expected_clean_tree","initial_stock_acceptance","fresh_base_observation"},"only publication fields added")
need(template["submission_repository"]=="tharunekam/open-math-agents","fork repository")
need(template["initial_stock_acceptance"]["source_sha256"]==initial["candidate_sha256"],"same accepted-source requirement")
need(all(template[k].startswith("REPLACE_WITH_") for k in ["upstream_base","submission_commit","expected_clean_tree"]),"future identities unfilled")
Draft202012Validator.check_schema(schema)
validator=Draft202012Validator(schema)
errors=sorted(validator.iter_errors(template),key=lambda e:str(list(e.path)))
need(len(errors)==14,"unfilled template remains invalid")
need({"submission_repository","submission_commit","expected_clean_tree","initial_stock_acceptance","fresh_base_observation"}.issubset(schema["required"]),"replay fields all required")
for key in ["session_id","target","candidate_path","candidate_sha256","candidate_git_blob","candidate_bytes","formal_commit","mathlib_commit","expected_target","expected_import_path","expected_import_git_blob","source_checkpoint","originals"]:
    need(schema["properties"][key]["const"]==initial[key],"schema exact fixed source constant")
utc_schema=schema["properties"]["fresh_base_observation"]["properties"]["observed_utc"]
utc_validator=Draft202012Validator(utc_schema,format_checker=FormatChecker())
utc_cases=["2026-12-12T02:44:00Z","2026-12-12T02:44:00.123Z","2026-12-12T02:44:00+00:00","2026-12-12T02:44:00.123+00:00"]
need(all(utc_validator.is_valid(s) for s in utc_cases),"valid UTC timestamps accepted")
need(not utc_validator.is_valid("REPLACE_WITH_ACTUAL_PUBLICATION_PREFLIGHT_UTC_TIMESTAMP") and not utc_validator.is_valid("2026-12-12T02:44:00+01:00"),"placeholder/non-UTC observation rejected")
before=json.loads((DRAFT/"active-initial-inputs-before.json").read_text())
after=json.loads((DRAFT/"active-initial-inputs-after.json").read_text())
need(before==after and len(after)==3,"active input before/after inventories")
for row in after:
    actual=digest((WORK/row["path"]).read_bytes())
    need(all(actual[k]==row[k] for k in actual),"active input unchanged "+row["path"])
source=digest((REPO/initial["candidate_path"]).read_bytes())
need(source=={"bytes":457496,"sha256":"e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978","git_blob":"89999144a3303ebbb0bb440a00663fa657407a03"},"active source unchanged")
report={
    "session_id":initial["session_id"],"reviewer":"submission_review","reviewed_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "status":"PASS_INERT_ACTUAL_FORK_DRAFT_INITIAL_ACCEPTANCE_PENDING",
    "draft_inventory":digest(raw_index),"indexed_files_rehashed":16,"total_packet_files_including_index":17,
    "independently_fetched_baseline_worker":independent["worker"],"baseline_accepted_actual_fork_run":48911553403,
    "baseline_workflow":digest(baseline["workflow"]),"baseline_driver":digest(baseline["driver"]),"baseline_receipt":digest(receipt),
    "workflow":digest(workflow),"driver":digest(driver),"template":digest(template_bytes),"schema":digest(schema_bytes),
    "workflow_only_name_and_path_changes":True,"driver_only_manifest_path_changes":True,"normalized_whole_driver_ast_identical":True,
    "helper_names":sorted(functions),"all_helper_asts_identical":True,"driver_assertions":sum(isinstance(n,ast.Assert) for n in ast.walk(new_ast)),
    "driver_root_parents_index":5,"embedded_python_blocks":3,
    "strict_replay_binding":{"actual_repository_commit_tree":True,"sole_fresh_canonical_parent":True,"exact_target_absent_at_parent":True,
        "only_one_added_regular_proof":True,"committed_worktree_evidence_archive_source_identical":True,
        "source_size_hash_blob_fixed":True,"canonical_tools_tree_and_catalog_identical":True,
        "before_after_submission_bindings_equal":True,"before_after_trusted_inputs_equal":True,
        "actual_tested_ids_in_receipt":True,"verification_mode_submission_replay_in_receipt":True},
    "stock_and_artifact_gates_identical_to_accepted_baseline":True,
    "manifest_preflight":{"schema_valid":True,"unfilled_template_rejected":True,"template_error_count":len(errors),
        "fixed_source_constants_preserved":True,"all_three_replay_fields_required":True,
        "source_checkpoint":initial["source_checkpoint"],"valid_UTC_forms_checked":utc_cases,
        "no_fabricated_positive_acceptance_fixture_created":True},
    "active_initial_workflow_manifest_driver_unchanged":after,"active_source_unchanged":source,
    "initial_official_acceptance":"PENDING","actual_fork_created":False,"draft_activated":False,"remote_mutations":False,
    "limits":["This inactive draft does not establish initial or replay acceptance and must not be used to publish before actual acceptance.",
        "The accepted baseline retains an initial-mode fallback when all three replay fields are absent; partial fields are rejected. Publication requires complete real-fork fields and an authenticated final receipt with verification_mode submission_replay.",
        "JSON Schema is a preparation aid, not evidence of acceptance or freshness. Actual receipt/artifact hashes and the observation must be authenticated; fresh_base_observation.commit must additionally equal upstream_base.",
        "The unchanged runtime driver validates the actual fork and stock result; it does not independently authenticate the template's initial_stock_acceptance/fresh_base_observation metadata. Publication preflight must substantiate those fields.",
        "If the current source changes after a rejected initial check, regenerate and review the fixed-source template. Never substitute different source bytes into these pins.",
        "The future source has four imports; dynamic guard/nonce/axiom reconstruction from the real replay trace remains required."]
}
(HERE/"independent-review.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({k:report[k] for k in ["status","workflow","driver","template","schema","indexed_files_rehashed","all_helper_asts_identical","driver_assertions","manifest_preflight","actual_fork_created","draft_activated"]},indent=2))
