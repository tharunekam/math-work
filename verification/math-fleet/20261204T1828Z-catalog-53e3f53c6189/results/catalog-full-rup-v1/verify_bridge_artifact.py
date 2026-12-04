#!/usr/bin/env python3
"""Verify bytes, exact inherited provenance and partial audit of the failed full RUP run.
ARCHIVE_BYTES is supplied by the trusted caller in memory. This verifier cannot accept a proof.
"""
from pathlib import Path,PurePosixPath
import argparse,hashlib,io,json,re,zipfile
def sha(b):return hashlib.sha256(b).hexdigest()
def main():
 p=argparse.ArgumentParser();p.add_argument("--observation",type=Path,required=True);p.add_argument("--packet",type=Path,required=True);a=p.parse_args();root=a.observation
 artifacts=json.loads((root/"artifacts.json").read_text())["artifacts"];assert len(artifacts)==1
 art=artifacts[0];run=json.loads((root/"run.json").read_text());job=json.loads((root/"job.json").read_text())
 raw=ARCHIVE_BYTES;assert len(raw)==art["size_in_bytes"];assert "sha256:"+sha(raw)==art["digest"]
 rb=(root/"recovered/research-helper-receipt.json").read_bytes();r=json.loads(rb)
 assert run["id"]==47412713856 and job["id"]==145320223027
 assert run["conclusion"]==job["conclusion"]=="failure"
 assert r["helper_check_passed"] is False and r["concrete_catalog_refutation_kernel_checked"] is False
 assert all(r[k] is False for k in ["official_checked","official_tools_check_sh_run","full_root_accepted","publication_ready"])
 assert art["workflow_run"]["id"]==run["id"] and art["workflow_run"]["head_sha"]==run["head_sha"]==r["evidence_commit"]
 assert art["workflow_run"]["head_branch"]==run["head_branch"]
 reqb=(a.packet/"helper-request.json").read_bytes();req=json.loads(reqb);u=req["reuse"]
 assert sha(reqb)==r["request_sha256"];assert r["pins"]==req["pins"] and r["reuse_specification"]==u
 priorb=(a.packet/"reference/passed-probe-receipt.json").read_bytes()
 refb=(a.packet/"reference/passed-probe-artifact-integrity.json").read_bytes()
 assert len(priorb)==u["receipt_bytes"] and sha(priorb)==u["receipt_sha256"] and sha(refb)==u["reference_integrity_sha256"]
 prior=json.loads(priorb);ref=json.loads(refb);refs={x["path"]:x for x in ref["files"]}
 assert ref["integrity_passed"] is True and ref["run_id"]==u["run_id"] and ref["artifact_id"]==u["artifact_id"]
 assert ref["commit"]==u["evidence_commit"] and ref["zip_sha256"]==u["zip_sha256"]
 assert all(prior[k] is True for k in ["helper_check_passed","kernel_compile_success","axioms_allowed","pinned_inputs_verified"])
 assert prior["pins"]==req["pins"] and prior["evidence_commit"]==u["evidence_commit"] and prior["official_checked"] is False
 modules={x["name"]:x for x in req["modules"]};old={x["module"]:x for x in prior["compile_ledger"]["modules"]}
 assert list(old)==u["module_names"] and len(old)==8
 names=[n for m in req["modules"] if m["name"] in old for n in m["declarations"]]
 assert len(names)==12 and set(prior["axioms"])==set(names)
 allowed={"propext","Classical.choice","Quot.sound"}
 assert all(set(v)<=allowed for v in prior["axioms"].values())
 members=[];reused=[];fresh=[];failed=[];skipped=[]
 with zipfile.ZipFile(io.BytesIO(raw)) as z:
  infos=z.infolist();assert len(infos)<=200 and sum(x.file_size for x in infos)<=512_000_000
  seen=set()
  for info in infos:
   path=PurePosixPath(info.filename)
   assert not path.is_absolute() and ".." not in path.parts and "\\" not in info.filename
   assert not info.is_dir() and info.filename not in seen and ((info.external_attr>>16)&0o170000)!=0o120000
   seen.add(info.filename);data=z.read(info);assert len(data)==info.file_size
   members.append({"path":info.filename,"bytes":len(data),"sha256":sha(data)})
  tab={x["path"]:x for x in members}
  assert z.read("research-helper-receipt.json")==rb==z.read("final-receipt.stdout.log")
  assert z.read("inherited-evidence/research-helper-receipt.json")==priorb
  assert z.read("inherited-evidence/artifact-integrity.json")==refb
  for name in seen:
   if name.startswith("inherited-evidence/") and name!="inherited-evidence/artifact-integrity.json":
    suffix=name.split("/",1)[1];assert suffix in refs
    assert tab[name]["bytes"]==refs[suffix]["bytes"] and tab[name]["sha256"]==refs[suffix]["sha256"]
  for name in ["helper-request.json","run_hosted.py","run_hosted.sh","run_full.py","build_full_certificate.py","fetch_previous.py"]:
   assert z.read(name)==(a.packet/name).read_bytes()
  for name,m in modules.items():
   assert tab["source/"+name+".lean"]["bytes"]==m["bytes"] and tab["source/"+name+".lean"]["sha256"]==m["sha256"]
  ledger=json.loads(z.read("compile-ledger.json"));assert ledger==r["compile_ledger"]
  assert [x["module"] for x in ledger["modules"]]==list(modules)
  assert ledger["runtime_pins_verified"] is True and ledger["source_hashes_verified"] is True
  assert ledger["dependency_heads"]["mathlib"]==req["pins"]["mathlib_commit"]
  for row in ledger["modules"]+[ledger["audit"]]:
   name=row["module"];audit=name=="A214294IndependentHelperAudit"
   sp=name+".lean" if audit else "source/"+name+".lean"
   assert tab[sp]["sha256"]==row["source_sha256"]
   assert tab[name+".jsonl"]["sha256"]==row["stdout_sha256"] and tab[name+".stderr.log"]["sha256"]==row["stderr_sha256"]
   obj="build/"+name+".olean"
   if row["scheduler_action"]=="reused_verified":
    assert name in old and row["kernel_compile_success"] is True and row["fresh_kernel_compilation_performed"] is False
    assert row["exit_code"] is None and row["command"]==[] and row["elapsed_seconds"]==0
    assert row["prior_run_id"]==u["run_id"] and row["prior_job_id"]==u["job_id"] and row["prior_artifact_id"]==u["artifact_id"]
    assert row["prior_receipt_sha256"]==u["receipt_sha256"] and row["prior_exit_code"]==old[name]["exit_code"]==0
    assert row["prior_elapsed_seconds"]==old[name]["elapsed_seconds"]
    assert row["source_sha256"]==old[name]["source_sha256"]==modules[name]["sha256"]
    assert row["olean_sha256"]==old[name]["olean_sha256"]==u["olean_sha256"][name]==tab[obj]["sha256"]
    for suffix in [".jsonl",".stderr.log"]:
     assert tab[name+suffix]["sha256"]==refs[name+suffix]["sha256"]
    reused.append(name)
   elif row["kernel_compile_success"] is True:
    assert row["scheduler_action"]=="compile" and row["fresh_kernel_compilation_performed"] is True
    assert row["exit_code"]==0 and row["stopped_for"] is None and row["compiler_errors"]==[] and row["json_parse_error_lines"]==[]
    assert tab[obj]["sha256"]==row["olean_sha256"];fresh.append(name)
   else:
    assert obj not in tab and "olean_sha256" not in row
    (skipped if row["scheduler_action"]=="skip" else failed).append(name)
  assert reused==u["module_names"] and fresh==["A214294IndependentHelperAudit"]
  assert failed==["CatalogPilot35"] and len(skipped)==11
  pilot=ledger["modules"][8];assert pilot["exit_code"]==-9 and pilot["kernel_compile_success"] is False
  def events(text):return {k:int(v) for k,v in (line.split() for line in text.splitlines())}
  before=events(pilot["cgroup_memory_events_before"]);after=events(pilot["cgroup_memory_events_after"])
  assert after["oom_kill"]>before["oom_kill"]
  expected_audit="".join("import "+n+"\n" for n in u["module_names"])+"\n"+"".join("#check "+n+"\n#print axioms "+n+"\n" for n in names)
  assert z.read("A214294IndependentHelperAudit.lean")==expected_audit.encode()
  reports={}
  for line in z.read("A214294IndependentHelperAudit.jsonl").decode().splitlines():
   if not line.strip():continue
   message=json.loads(line);assert message.get("severity")!="error";data=str(message.get("data","")).strip()
   for name in names:
    match=re.fullmatch("'"+re.escape(name)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",data)
    if match:
     assert name not in reports;reports[name]=[] if match[1] is None else [x.strip() for x in match[1].split(",") if x.strip()]
  assert reports==r["axioms"] and set(reports)==set(names) and all(set(v)<=allowed for v in reports.values())
  assert r["diagnostic_audit_scope"]=="successful_modules_only" and len(r["missing_axiom_reports"])==80
  post=json.loads(z.read("post-validation.json"))
  assert post["all_inputs_unchanged"] is True and post["inherited_objects_unchanged"] is True and post["full_driver_unchanged"] is True
  pre_present="research-helper-receipt.before-finalizer.json" in seen
  changed=None
  if pre_present:
   pre=json.loads(z.read("research-helper-receipt.before-finalizer.json"))
   changed=sorted(k for k in set(pre)|set(r) if pre.get(k)!=r.get(k));assert set(changed)<={"created_utc"}
 result={"kind":"failed_concrete_catalog_artifact_integrity_review","integrity_passed":True,
  "run_id":run["id"],"commit":run["head_sha"],"artifact_id":art["id"],"zip_bytes":len(raw),"zip_sha256":sha(raw),
  "raw_receipt_bytes":len(rb),"raw_receipt_sha256":sha(rb),"exact_console_receipt_matches_artifact":True,
  "pre_finalizer_snapshot_present":pre_present,"pre_finalizer_difference_fields":changed,
  "request_driver_shell_and_full_runners_match_frozen_packet":True,"all_source_and_stdout_stderr_hashes_match":True,
  "compile_ledger_exactly_matches":True,"inherited_evidence_matches_pinned_accepted_artifact":True,
  "reused_verified_modules":reused,"fresh_compiled_modules":fresh,"failed_modules":failed,"skipped_modules":skipped,
  "pilot_oom_kill_observed":True,"hosted_helper_check_passed":False,"audit_scope":"successful_modules_only","axiom_report_count":12,
  "cannot_accept_new_proofs":True,"fresh_checker_executed_by_reader":False,"official_checked":False,"full_root_accepted":False,
  "publication_ready":False,"files":members,"reviewer_script_sha256":sha(Path(__file__).read_bytes())}
 (root/"artifact-integrity.json").write_text(json.dumps(result,indent=2)+"\n")
 print(json.dumps({k:v for k,v in result.items() if k!="files"},indent=2))
if __name__=="__main__":main()
