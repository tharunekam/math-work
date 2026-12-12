#!/usr/bin/env python3
"""Read-only semantic and exact-diff review of the inert Outer61 stock harness."""
from pathlib import Path, PurePosixPath
import ast
import datetime
import hashlib
import json
import re
import yaml

HERE = Path(__file__).resolve().parent
WORK = HERE.parents[2] / "math-work"
PREFIX = "verification/erdos1052/session-n2xr/outer61-subset"
def hashes(data):
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),
        "git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
def require(ok, message):
    if not ok: raise SystemExit("FAIL: " + message)
old_w = (HERE/"baseline-workflow.yml").read_bytes()
old_d = (HERE/"baseline-driver.py").read_bytes()
new_w = (WORK/".github/workflows/erdos1052-outer61-n2xr.yml").read_bytes()
new_d = (WORK/PREFIX/"check.py").read_bytes()
manifest_bytes = (WORK/PREFIX/"candidate-manifest.json").read_bytes()
m = json.loads(manifest_bytes)
require(hashes(old_w)["git_blob"]=="fc57ae8b0379eddf230fb438fae8559c37ede966","independently fetched baseline workflow")
require(hashes(old_d)["git_blob"]=="b92a034939f5837e0fb26d3f691330c2a8f6f071","independently fetched baseline driver")
require(hashes(new_w)=={"bytes":7123,"sha256":"9ac6a77f242937f475ce27392fe358b5f85ff7b4c23ed728701f88e9fd3a968f","git_blob":"0a744b320fab38d63bc666b279a32e9f056ee906"},"proposed workflow frozen identity")
require(hashes(new_d)=={"bytes":5263,"sha256":"18d8b6e5dc710c8d50a57220eaaa4e812b83f615004dc16372c3cf743c7ecda5","git_blob":"7e21f8b02d6987aa26c24b6fe582a63e30bd3883"},"proposed driver frozen identity")
replacements = [
    ("Erdős 1052 prime127-257 H3 exact verification n2xr","Erdős 1052 outer61 subset exact verification n2xr",1),
    ("exact_h3:","exact_outer61:",1),
    ("prime257-h3","outer61-subset",6),
    ("erdos1052-prime257-n2xr","erdos1052-outer61-n2xr",2),
    ("E1052Prime257N2xr","E1052Outer61N2xr",1),
    ("exact H3 wrapper-depth candidate","exact outer61 subset lexical candidate",1),
    ("e1052-prime257-n2xr-","e1052-outer61-n2xr-",1),
]
rebuilt = old_w.decode()
for old, new, count in replacements:
    require(rebuilt.count(old)==count,"workflow replacement cardinality " + old)
    rebuilt = rebuilt.replace(old,new)
require(rebuilt.encode()==new_w,"workflow consists only of listed label/path substitutions")
old_manifest_path = "verification/erdos1052/session-n2xr/prime257-h3/candidate-manifest.json"
new_manifest_path = PREFIX+"/candidate-manifest.json"
require(old_d.count(old_manifest_path.encode())==1,"single driver manifest literal")
require(old_d.replace(old_manifest_path.encode(),new_manifest_path.encode())==new_d,"driver only changes manifest path")
old_ast = ast.parse(old_d.decode())
new_ast = ast.parse(new_d.decode())
normalized_ast = ast.parse(new_d.decode().replace(new_manifest_path,old_manifest_path))
require(ast.dump(old_ast,include_attributes=False)==ast.dump(normalized_ast,include_attributes=False),"all driver semantics identical after path normalization")
require(PurePosixPath("/runner/evidence/"+PREFIX+"/check.py").parents[4]==PurePosixPath("/runner/evidence"),"parents[4] resolves exact evidence checkout")
workflow = yaml.load(new_w.decode(),Loader=yaml.BaseLoader)
require(workflow["permissions"]=={"contents":"read"},"read-only workflow permissions")
require(workflow["on"]=={"push":{"branches":["swarm/problem-Erdos1052.erdos_1052"],"paths":[new_manifest_path,".github/workflows/erdos1052-outer61-n2xr.yml"]}},"owned activation paths")
require(list(workflow["jobs"])==["exact_outer61"],"one owned job")
job = workflow["jobs"]["exact_outer61"]
require(job["runs-on"]=="ubuntu-24.04" and job["timeout-minutes"]=="160","runner and job timeout unchanged")
steps = job["steps"]
checkouts = [s for s in steps if s.get("uses","").startswith("actions/checkout")]
require(len(checkouts)==3 and all(s["uses"]=="actions/checkout@11d5960a326750d5838078e36cf38b85af677262" for s in checkouts),"checkout pins")
require(all(s["with"]["persist-credentials"]=="false" for s in checkouts),"checkout credential behavior")
require(checkouts[0]["with"]["ref"]=="$"+"{{ github.sha }}","immutable worker source checkout")
require(checkouts[0]["with"]["sparse-checkout"].splitlines()==["lemmas/E1052Outer61N2xr",PREFIX],"owned source/evidence checkout")
require(checkouts[1]["with"]["repository"]=="lefttosolve2/open-math-agents" and checkouts[1]["with"]["ref"]=="$"+"{{ steps.inputs.outputs.base }}","canonical base checkout")
require(checkouts[2]["with"]["ref"]=="9097e2f90e66d2f6244209cb1c07f7120d17ec53","formal pin")
python_blocks = []
for step in steps:
    if "run" not in step: continue
    python_blocks.extend(re.findall(r"python3 - <<'PY'\n(.*?)\nPY(?:\n|$)",step["run"],re.S))
require(len(python_blocks)==3,"all embedded Python blocks captured")
for block in python_blocks: ast.parse(block)
stock_step = next(s for s in steps if s.get("name")=="Run unchanged stock checker and exact statement guard")
require(stock_step["run"].strip()=="python3 evidence/"+PREFIX+"/check.py","exact driver launch path")
index_step = next(s for s in steps if s.get("name")=="Bind every archived byte")
archive_step = next(s for s in steps if s.get("name")=="Archive full source, verdict, commands and streams")
require(index_step["if"]==archive_step["if"]=="always()","failure evidence retained")
require(archive_step["uses"]=="actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02","artifact action pin")
require(archive_step["with"]=={"name":"e1052-outer61-n2xr-"+"$"+"{{ github.sha }}","path":"results/","if-no-files-found":"error","retention-days":"60"},"full result archive behavior")
driver = new_d.decode()
required_driver_fragments = [
    'env["OMA_CHECK_GIT_SOURCE"] = "1"',
    'assert inputs_before == inputs_after',
    'assert source.stat().st_size <= 524288',
    'code = run("stock-check", ["bash","-x","tools/check.sh",target,str(verdict)],checker,env)',
    'assert code == 0, ("stock checker exit",code,v)',
    'assert v.get("ok") and v.get("verdict") == "accepted" and v.get("polarity") == "proof",v',
    'assert v.get("target") == manifest["expected_target"] and v.get("file") == target,v',
    'assert "Lean (version 4.33.1," in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version, version',
    'with out.open("wb") as stdout, err.open("wb") as stderr:',
    'subprocess.run(argv, cwd=cwd, env=env, stdout=stdout, stderr=stderr, timeout=timeout).returncode',
    'if code == 2 and verdict.exists():',
    'if v.get("verdict") == "fault" and v.get("reason","").startswith("could not build imported module "):',
    'build = run("canonical-prebuild", ["timeout","3600","lake","build",lint["imports"]],formal,env)',
    'code = run("stock-check-after-prebuild",["bash","-x","tools/check.sh",target,str(verdict)],checker,env)',
]
for fragment in required_driver_fragments: require(fragment in driver,"preserved strict driver gate")
require('assert diff=="A\\t"+target,diff' in new_w.decode(),"one-file staged diff gate")
require('assert not subprocess.check_output(["git","ls-tree","HEAD","--",target],text=True).strip()' in new_w.decode(),"exact target absence gate")
require('assert subprocess.check_output(["git","rev-parse","HEAD:"+m["expected_import_path"]],text=True).strip()==m["expected_import_git_blob"]' in new_w.decode(),"canonical prerequisite binding")
require('pathlib.Path("../results/submission.lean").write_bytes(pathlib.Path(target).read_bytes())' in new_w.decode(),"complete source archived")
require('sudo fallocate -l 12G /swap-e1052-n2xr' in new_w.decode(),"unchanged swap allocation")
require('890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235' in new_w.decode(),"Lean tarball checksum")
canonical = json.loads((HERE/"canonical-base-readbacks.json").read_text())
source_review = json.loads((HERE/"source-review.json").read_text())
claim = json.loads((HERE/"immutable-provenance.json").read_text())["claim"]
require(m["session_id"]=="sess-20261211-2304-n2xr" and m["claim_commit"]=="83aa8be71749acf751e945b651c651b00fc86bf9","manifest owner")
require(set(m["claim_scopes"])==set(claim["scopes"]),"manifest exact claimed scopes")
require(m["target"]==claim["target"] and m["candidate_path"]==claim["owned_source"],"manifest registered scope")
require(m["candidate_bytes"]==source_review["candidate"]["bytes"] and m["candidate_sha256"]==source_review["candidate"]["sha256"] and m["candidate_git_blob"]==source_review["candidate"]["git_blob"],"manifest exact candidate triple")
require(m["expected_target"]==source_review["signature"].removeprefix("theorem OMA.solution : ").removesuffix(" := by"),"manifest exact theorem signature")
require(m["expected_import_path"]==claim["parent_import"] and m["expected_import_git_blob"]==canonical["parent_import"]["sha"]=="a85f570615805b4f734d39b1c2969d3d8f81d114","manifest canonical prerequisite")
require(m["upstream_base"]==canonical["canonical_base"]==canonical["commit"]["sha"]=="2a355cce5381d07338e3db2c57fb89a00ec1f6b1","manifest canonical base")
require(canonical["root_tree"]["sha"]==canonical["commit"]["tree"]["sha"],"canonical root binding")
rootmap = {x["path"]:x for x in canonical["root_tree"]["tree"]}
require(rootmap["tools"]["sha"]==canonical["tools_tree"]["sha"]=="83f9c965455be41ed173b8ee5ab2ce9eae341a31","current tools binding")
require(rootmap["data"]["sha"]==canonical["data_tree"]["sha"]=="5830d85bc1e58a2bf0ed553f725d1fe3efd1589d","current catalog tree binding")
require(not canonical["tools_tree"]["truncated"] and not canonical["data_tree"]["truncated"],"complete critical tree entries")
actual = {"tools/"+x["path"]:x["sha"] for x in canonical["tools_tree"]["tree"]}
actual.update({"data/"+x["path"]:x["sha"] for x in canonical["data_tree"]["tree"]})
require(len(m["known_canonical_checker_blobs"])==6,"six pinned critical files")
for path, sha in m["known_canonical_checker_blobs"].items(): require(actual[path]==sha,"canonical pinned " + path)
absence = canonical["exact_proof_absence"]
require(absence["isError"] and absence["structuredContent"]["error_data"]["status"]=="404","target absent at frozen canonical base")
require(m["formal_commit"]=="9097e2f90e66d2f6244209cb1c07f7120d17ec53" and m["mathlib_commit"]=="0df444a360eaa60ab8c11dca51a86af692955474","toolchain pins")
originals = []
for row in m["originals"]:
    p = WORK/row["path"]; h=hashes(p.read_bytes());require(h["git_blob"]==row["git_blob"],"preserved original " + row["path"])
    originals.append({"path":row["path"],**h})
require(len(originals)==2 and originals[0]["git_blob"]=="1018955de219b5e505dde4a9f782dcdc01ff3a71" and originals[1]["git_blob"]=="072076b3c7eb2de82a59544d4640de3b91f6c1f7","original source and failed-verdict bindings")
require(m["original_failed_run"]==47860483246 and m["original_failed_job"]==146772933733,"prior run attribution")
require(not any(k in m for k in ["submission_repository","submission_commit","expected_clean_tree"]),"initial staged check not mislabeled as actual-fork replay")
checkpoint=m.get("source_checkpoint")
require(checkpoint=="46c480cb69b9f9e9f25e2e6d4659c3038ca9d212","final source checkpoint")
require(hashes(manifest_bytes)=={"bytes":2583,"sha256":"f9bf222e547a783e1d6f184bf6487f0d7cb842a7d276dc00c25eef7635c5731f","git_blob":"ee408795319b637b8dbb091607b8db40d022f2a6"},"final manifest identity")
previous_manifest=json.loads((HERE/"proposed-manifest-before-checkpoint.json").read_text())
require({k:v for k,v in m.items() if k!="source_checkpoint"}==previous_manifest and "source_checkpoint" not in previous_manifest,"only informational checkpoint added")
checkpoint_readback=json.loads((HERE/"source-checkpoint-readback.json").read_text())
require(checkpoint_readback["source_checkpoint"]==checkpoint and checkpoint_readback["remote_candidate_equals_local_full_UTF8_bytes"] and checkpoint_readback["remote_candidate_only_two_space_edit_from_remote_original"],"independent immutable checkpoint source equality")
for name, content in [("proposed-workflow.yml",new_w),("proposed-driver.py",new_d),("proposed-manifest.json",manifest_bytes)]:
    (HERE/name).write_bytes(content)
report = {
    "session_id":"sess-20261211-2304-n2xr","reviewer":"submission_review","reviewed_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "status":"PASS_INDEPENDENT_SOURCE_AND_INERT_HARNESS_REVIEW_FULL_STOCK_PENDING",
    "baseline_worker":"01f61a3ec7760ca9c152e8256fcc4c68662c863b","baseline_accepted_run":48907726964,
    "baseline_workflow":hashes(old_w),"baseline_driver":hashes(old_d),
    "workflow":hashes(new_w),"driver":hashes(new_d),"manifest":hashes(manifest_bytes),
    "workflow_only_allowed_substitutions":True,"workflow_substitutions":[{"from":a,"to":b,"count":c} for a,b,c in replacements],
    "driver_only_manifest_path_changed":True,"normalized_driver_ast_identical":True,
    "driver_assertions":sum(isinstance(n,ast.Assert) for n in ast.walk(new_ast)),
    "driver_root_parents_index":4,"embedded_python_blocks":3,"owned_trigger_paths_only":True,
    "canonical_base":m["upstream_base"],"canonical_tools_tree":canonical["tools_tree"]["sha"],"canonical_data_tree":canonical["data_tree"]["sha"],
    "canonical_critical_blobs":m["known_canonical_checker_blobs"],"canonical_prerequisite_git_blob":m["expected_import_git_blob"],"exact_target_absent":True,
    "source_binding":source_review["candidate"],"source_checkpoint":checkpoint,"source_checkpoint_independently_verified":True,"originals":originals,
    "preserved_limits":{"proof_bytes":524288,"job_minutes":160,"import_prebuild_seconds":3600,"swap_GiB":12,"artifact_retention_days":60},
    "acceptance_semantics":{"official_stock_command":["bash","-x","tools/check.sh","proofs/"+m["target"]+".lean","RESULTS/verdict.json"],
        "expected_target":m["expected_target"],"require_exit_zero":True,"require_ok":True,"require_accepted":True,"require_proof_polarity":True,"require_exact_target_and_file":True,
        "git_source_mode":True,"canonical_before_after_equal":True,
        "prebuild_retry":"Only after stock exit 2 with official fault reason beginning could not build imported module; original verdict retained, timeout 3600 canonical import build, unchanged stock re-run."},
    "artifact_semantics":{"full_source_and_manifest_archived":True,"tested_commit_tree_and_proof_blob_archived":True,
        "raw_untruncated_stdout_stderr_for_each_driver_command":True,"commands_include_exit_duration_cwd_stream_hashes":True,
        "raw_receipt_printed_and_archived":True,"official_verdict_preserved":True,
        "all_result_files_indexed_by_path_bytes_sha256":True,"index_and_archive_steps_always_run":True,
        "upload_bound_to_worker_sha":True,
        "future_authentication":"Authenticate completed run/job/worker and ZIP/index bytes; compare source/manifest/receipt/commands/trusted snapshots. Reconstruct the exact guard insertion and appended nonce/axiom diagnostic positions from this source's four imports and raw stock trace; do not reuse another target's offsets. Optional prebuild files must agree with preserved initial official fault and exact command sequence."},
    "classification":"This is an inert initial canonical staged-submission harness, not an actual-fork replay and not proof acceptance.",
    "full_candidate_executed_by_this_review":False,"stock_launched_by_this_review":False,"mathematical_acceptance":False,"remote_mutations":False,
    "limits":["The final manifest is frozen at the reported hash; a later modification requires an explicit new binding and review.","Static gate preservation is not a replacement for official exact-stock acceptance.","Future source/manifest/artifact bindings must be tied to the actual worker commit and actual run, not the accepted H3 baseline run."]
}
(HERE/"harness-review.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({k:report[k] for k in ["status","workflow","driver","manifest","driver_assertions","embedded_python_blocks","canonical_base","canonical_tools_tree","source_checkpoint","mathematical_acceptance"]},indent=2))
