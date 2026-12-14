#!/usr/bin/env python3
"""Cross-check the original successful read-only collector; never execute it."""
import base64,json
from decode import ROOT,recover,sha,blob,jloads
m=jloads((ROOT/"metadata.json").read_bytes())
a=jloads((ROOT/"row682-collector-acquisition.json").read_bytes())
r=jloads((ROOT/"row682-collector-reconciliation.json").read_bytes())
stages=recover(682);f={x["path"]:base64.b64decode(x["base64"],validate=True) for x in stages["complete"]["payload"]["files"]}
checks=[]
def ck(name,pass_):
 checks.append({"check":name,"pass":bool(pass_)})
 if not pass_:raise AssertionError(name)
def pin(b,p):return len(b)==p["bytes"] and sha(b)==p["sha256"] and ("git_blob" not in p or blob(b)==p["git_blob"])
run=m["collector682"]["run"];jobs=m["collector682"]["jobs"]["jobs"];claim=next(x for x in m["claim"]["rows"] if x["row"]==682)
ck("actual collector run",run["id"]==49241430896 and run["head_sha"]==claim["collector_head"] and run["status"]=="completed" and run["conclusion"]=="success" and run["run_attempt"]==1 and run["path"]==".github/workflows/e1052-row682-qx4d-collect.yml")
ck("actual collector job",len(jobs)==1 and jobs[0]["id"]==151488647959 and jobs[0]["status"]=="completed" and jobs[0]["conclusion"]=="success")
ck("collector execution context",a["execution"]=={"GITHUB_REPOSITORY":"tharunekam/math-work","GITHUB_RUN_ATTEMPT":"1","GITHUB_RUN_ID":"49241430896","GITHUB_SHA":claim["collector_head"]})
ck("collector authenticated native outcome",a["success"] is True and a["authentication_succeeded"] is True and a["native_row_verified"] is True and a["proof_outcome"]=="PROVED_EXACT_ROW_682" and a["errors"]==[])
ck("strong reconciliation outcome",r["authentication_status"]=="passed" and r["proof_outcome"]=="PROVED_EXACT_ROW_682" and r["native_row_verified"] is True)
ck("no collector proof/run side effects",a["lean_rerun"] is False and a["git_writes"] is False and r["collector_executes_Lean"] is False and r["collector_writes_Git"] is False)
ck("original source execution identity",a["source_activation"]==r["activation"]==claim["activation_commit"] and a["source_run_id"]==r["run_id"]==49238259127 and a["source_run_attempt"]==r["attempt"]==1 and a["source_job_id"]==r["job_id"]==151478266150)
ck("original conclusions",a["original_conclusions"]=={"job":"success","run":"success"})
ck("unchanged actual acquired inputs",a["input_bindings_before"]==a["input_bindings_after"])
collector=(ROOT/"row682-reconciler.py").read_bytes();wrapper=(ROOT/"row682-collector-wrapper.py").read_bytes()
ck("exact immutable reconciler",pin(collector,a["collector_pin"]) and a["collector_pin"]["git_blob"]=="666fc1fe6bf62f574dbacb30df06073e429f058a" and a["collector_commit"]=="e59f07f81b3bfbb7f49e94be13d6246a942676f3")
ck("exact immutable wrapper",sha(wrapper)=="e30c8b0e81446b33dda0f5ce3627034af3b8e8967e6c8bfe915f734d121b3fac" and blob(wrapper)=="f63420f9ade71ba24116ce67ab1334321899b186")
ck("real collector command success",a["command"]["exit_code"]==0 and a["command"]["timed_out"] is False and a["command"]["elapsed_seconds"]<a["command"]["timeout_seconds"]==600 and a["command"]["argv"][0:2]==["/usr/bin/python3","-I"])
ck("reconciliation raw binding",pin((ROOT/"row682-collector-reconciliation.json").read_bytes(),a["reconciliation"]))
ck("raw original log exact",pin(stages["complete"]["log_bytes"],r["raw_job_log"]) and pin(stages["complete"]["log_bytes"],a["input_bindings_before"]["job.log"]))
for key,path in [("prepare_receipt","prepare-result.json"),("prove_receipt","prove-result.json"),("proof_receipt","proof/result.json"),("runtime_install_receipt","setup/runtime-install.json")]:
 ck("raw original receipt equals collected "+key,r[key]==jloads(f[path]))
gen=jloads(f["generation/commands.json"])
ck("all five generation summaries",len(r["generation_commands"])==len(gen)==5)
for actual,summary in zip(gen,r["generation_commands"]):
 ck("generation summary "+str(actual["index"]),all(summary[k]==actual[k] for k in ["index","label","status","exit_code","failure_reason"]))
 for kind,record in summary["streams"].items():
  ck("generation stream path "+record["path"],record["path"]=="generation/"+actual[kind]["path"])
  ck("generation stream bytes "+record["path"],pin(f[record["path"]],record))
for path,p in r["authenticated_control_copies"].items():ck("original control bytes "+path,pin(f["provenance/"+path],p))
artifacts=m["rows"][0]["artifacts"]["artifacts"]
for stage,env in stages.items():
 d=r["artifacts"][stage];actual=next(x for x in artifacts if x["id"]==d["id"])
 ck("original ZIP API identity "+stage,d["actual_zip"]["bytes"]==actual["size_in_bytes"] and "sha256:"+d["actual_zip"]["sha256"]==actual["digest"] and actual["name"]==d["name"])
 ck("original ZIP before/after binding "+stage,d["actual_zip"]==a["input_bindings_before"][stage+".zip"])
 ck("exact original transport header "+stage,d["export"]==env["header"])
 ck("exact original native index "+stage,d["native_parts"]==[{k:x[k] for k in ["path","bytes","sha256"]} for x in env["payload"]["binary_artifact_entries"]])
 ck("all original member-body authentication "+stage,d["all_member_bodies_independently_hashed"] is True and d["files"]==(73 if stage=="prepared" else 328))
ck("reported full proof gate",r["actual_segments"]==23 and r["source_modules"]==29 and r["proof_commands"]==61 and r["named_axiom_reports"]==46 and r["native_object_report_bodies_authenticated"]==30 and r["literal_original_contracts"]=="all_three_exact")
ck("no expanded outcome",r["registered_H3_proved"] is False and r["root_proved"] is False and r["stock_verdict"] is None and a["registered_H3_proved"] is False and a["root_proved"] is False and a["stock_verdict"] is None)
ck("honest SDK limit",r["runtime_binary_bodies_independently_hashed_by_collector"] is False and r["kernel_mode"]=="each_target_module_separately_not_fresh_transitive")
report={"schema_version":1,"status":"PASS_ROOT_ORIGINAL_COLLECTOR_BINDINGS","session_id":m["claim"]["session_id"],"claim_commit":m["claim_commit"],"row":682,"original_run_id":49238259127,"collector_run_id":49241430896,"collector_head":claim["collector_head"],"checks_passed":len(checks),"checks":checks,"collector_proof_outcome":"PROVED_EXACT_ROW_682","reconciliation_bytes":241330,"reconciliation_sha256":sha((ROOT/"row682-collector-reconciliation.json").read_bytes()),"original_prepared_ZIP":r["artifacts"]["prepared"]["actual_zip"],"original_complete_ZIP":r["artifacts"]["complete"]["actual_zip"],"prepared_ZIP_members":73,"complete_ZIP_members":328,"native_object_report_bodies_authenticated_by_original_collector":30,"local_ZIP_or_native_body_download":False,"local_Lean_rerun":False,"scope":"Authenticates the actual original read-only collector and matches its original source/command/receipt data to independently recovered original exports. Its ZIP hashing occurred in that hosted collector, not in this local audit. No SDK body replay, whole-H3, stock or upstream conclusion."}
(ROOT/"row682-root-collector-audit.json").write_text(json.dumps(report,separators=(",",":"))+"\n")
print(json.dumps({k:v for k,v in report.items() if k!="checks"},separators=(",",":")))

