import sys,tty,os,json,tempfile,pathlib,ast,importlib.util,hashlib,copy,math
from datetime import datetime,timezone,timedelta
tty.setraw(sys.stdin.fileno());n=int(sys.argv[1]);print("READY "+str(n),flush=True);data=b""
while len(data)<n:data+=os.read(sys.stdin.fileno(),min(65536,n-len(data)))
p=json.loads(data);checks={}
with tempfile.TemporaryDirectory() as d:
 root=pathlib.Path(d);packet=root/"packet";packet.mkdir()
 for name,source in p["files"].items():
  target=packet/name;target.parent.mkdir(parents=True,exist_ok=True);target.write_text(source)
 (root/"mixed_reuse_reader.py").write_text(p["base"])
 path=root/"verify_sharded_rup.py";path.write_text(p["reader"]);ast.parse(p["reader"])
 spec=importlib.util.spec_from_file_location("sharded_reader",path)
 reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
 checks["python_syntax_and_pinned_independent_base_import"]=True
 C,profile,files=reader.B.frozen_packet(packet,p["manifest"].encode(),(packet/"helper-request.json").read_bytes())
 prior,prior_table,prior_rows=reader.B.inherited_references(packet,C)
 checks["full_frozen_packet_and_accepted_prior_references"]=True
 groups=C["proof_groups"];by_name={m["name"]:m for m in C["modules"]}
 all_names=[n for m in C["modules"] for n in m["declarations"]]
 expected_leaves=["Packing35.CatalogRupReview.atomic_step_%05d"%i for i in range(19836)]
 assert len(all_names)==len(set(all_names))==19927
 position=0
 for g in groups:
  assert g["start"]==position and g["dense_start"]==56519+position
  assert by_name[g["module"]]["declarations"][:-1]==expected_leaves[position:position+g["count"]]
  position+=g["count"]
 assert position==19836 and sum(g["hints"] for g in groups)==1183030
 final_names=[n for m in reader.final_scope(C["modules"]) for n in m["declarations"]]
 group_names=[n for g in groups for n in by_name[g["module"]]["declarations"]]
 assert len(group_names)==19914 and len(final_names)==91 and len(set(group_names+final_names))==19927
 assert len(group_names+final_names)==20005 and len(set(group_names)&set(final_names))==78
 checks["independent_complete_indices_and_distinct_repeated_report_accounting"]=True
 # All following timing/receipt controls are explicitly synthetic, not proofs.
 origin=datetime(2026,12,4,tzinfo=timezone.utc)
 stamp=lambda t:(origin+timedelta(seconds=t)).isoformat()
 def row(name,start,elapsed,cap,rss=1900000):
  return {"module":name,"scheduler_action":"compile","kernel_compile_success":True,
   "configured_cap_seconds":cap,"timeout_seconds":cap,"elapsed_seconds":elapsed,
   "started_utc":stamp(start),"deadline_utc":stamp(start+cap),"process_rss_abort_kib":2600000,
   "peak_rss_kib":rss,"cgroup_memory_events_before":"oom 0\noom_kill 0\noom_group_kill 0\n",
   "cgroup_memory_events_after":"oom 0\noom_kill 0\noom_group_kill 0\n",
   "_synthetic_resource_control":True}
 pilot=C["pilot_group"];pg=next(g for g in groups if g["module"]==pilot)
 elapsed=74.34;records={pilot:row(pilot,10,elapsed,180,2074996)}
 audits={pilot:row("CatalogAtomicAudit%03d"%pg["number"],84.34,1,15,1570000)}
 caps={g["module"]:max(10,math.ceil(3+1.35*elapsed*g["hints"]/35674)) for g in groups if g["module"]!=pilot}
 clocks=[85.44,85.44]
 for g in sorted([g for g in groups if g["module"]!=pilot],key=lambda x:x["hints"],reverse=True):
  worker=min(range(2),key=lambda i:clocks[i]);start=clocks[worker];name=g["module"]
  duration=caps[name]*0.6
  records[name]=row(name,start,duration,caps[name])
  audits[name]=row("CatalogAtomicAudit%03d"%g["number"],start+duration+0.01,1,15,1570000)
  clocks[worker]=start+duration+1.02
 root_start=max(clocks)+0.1;records[C["root_module"]]=row(C["root_module"],root_start,2,120)
 final=row(reader.AUDIT,root_start+2.1,1,120,1570000)
 plan={"actual_group_caps_seconds":caps,"conservative_parallel_cap_bound_seconds":
  (sum(c+15 for c in caps.values())+max(c+15 for c in caps.values()))/2,
  "available_group_seconds":2600,"accepted":True,"parallelism":2,"pilot_group":pilot,"pilot_hints":35674,
  "pilot_elapsed_seconds":elapsed,"pilot_peak_rss_kib":2074996,"pilot_audit_elapsed_seconds":1,
  "pilot_audit_peak_rss_kib":1570000,"calibration_factor":1.35,"per_group_audit_cap_seconds":15,
  "estimate_only":True,"kernel_result_inferred_from_timing":False}
 inherited=[{"module":n,"scheduler_action":"reused_verified"} for n in C["reuse"]["module_names"]]
 ledger={"modules":inherited+[records[g["module"]] for g in groups]+[records[C["root_module"]]],
  "group_audits":[audits[g["module"]] for g in groups],"audit":final,"pilot_plan":plan,
  "absolute_compile_budget_seconds":3000,"configured_max_compile_budget_seconds":3000,
  "audit_reserve_seconds":120,"assembly_reserve_seconds":120,"per_group_audit_seconds":15,
  "parallel_proof_groups":2,"process_rss_abort_kib":2600000,"started_utc":stamp(0),"finished_utc":stamp(root_start+3.2)}
 gates=reader.resource_gates_sharded(ledger,C)
 assert all(gates.values()),gates
 checks["synthetic_complete_resource_and_concurrency_control"]=True
 variants=[]
 bad=copy.deepcopy(ledger);bad["modules"][8]["peak_rss_kib"]=2600001;variants.append(bad)
 bad=copy.deepcopy(ledger);bad["pilot_plan"]["actual_group_caps_seconds"][groups[0]["module"]]+=1;variants.append(bad)
 bad=copy.deepcopy(ledger);bad["audit_reserve_seconds"]=119;variants.append(bad)
 bad=copy.deepcopy(ledger);bad["audit"]["started_utc"]=stamp(0);variants.append(bad)
 bad=copy.deepcopy(ledger);bad["modules"][8]["started_utc"]=stamp(85.44);bad["modules"][8]["deadline_utc"]=stamp(95.44);variants.append(bad)
 for v in variants:assert not all(reader.resource_gates_sharded(v,C).values())
 checks["rss_cap_reserve_order_and_third_process_tamper_controls_rejected"]=True
 receipt={"request_sha256":reader.REQUEST_SHA,"evidence_commit":"a"*40,"pins":C["pins"],
  "source_sha256":{m["name"]:m["sha256"] for m in C["modules"]},
  "receipt_schema":"complete_sharded_catalog_refutation_audits_v1","packet_kind":C["packet_kind"],
  "packet_revision":1,"module_count":87,"theorem_count":19927,"new_theorem_count":19915,
  "dependency_theorem_count":12,"inherited_module_count":8,"fresh_module_count":79,
  "group_audit_module_count":78,"final_audit_module_count":1,"inherited_modules_are_fresh_compilations":False,
  "research_helpers_only":True,"official_checked":False,"official_tools_check_sh_run":False,
  "full_root_accepted":False,"publication_ready":False,"exit_code":0,"helper_check_passed":True,
  "kernel_compile_success":True,"all_compiled_output_files_verified":True,"pinned_inputs_verified":True,
  "axioms_allowed":True,"complete_audit_coverage_passed":True,"concrete_catalog_refutation_kernel_checked":True,
  "checked_positive_additions":19836,"checked_group_count":78,
  "full_catalog_statement":"Packing35.CatalogRupCore.Impossible Packing35.CatalogRupReview.catalogDB 56519",
  "required_unique_axiom_report_count":19927,"observed_unique_axiom_report_count":19927,
  "observed_raw_axiom_report_count":20005,"missing_declaration_count":0,"unexpected_declaration_count":0,
  "successful_group_audits":78,"invalid_group_audits":[],"repeated_group_summary_reports_observed":78,
  "repeat_scope_valid":True,"final_audit_report_count":91,"reuse_specification":C["reuse"]}
 gates=reader.receipt_gates(receipt,C,{"conclusion":"success"},{"conclusion":"success"},"a"*40,0)
 assert all(gates.values()),gates
 for key,value in [("checked_positive_additions",19835),("observed_unique_axiom_report_count",19926),
  ("observed_raw_axiom_report_count",20004),("repeated_group_summary_reports_observed",77),
  ("official_checked",True),("all_compiled_output_files_verified",False)]:
  bad=copy.deepcopy(receipt);bad[key]=value
  assert not all(reader.receipt_gates(bad,C,{"conclusion":"success"},{"conclusion":"success"},"a"*40,0).values())
 checks["exact_named_trace_counts_official_scope_and_output_gates_enforced"]=True
 # A malformed ZIP is rejected before any artifact-backed acceptance.
 try:
  reader.verify_artifact_bytes(b"bad",{"artifacts":[]} ,b"{}",{},C,profile,{}, {},packet,files,prior,prior_table,prior_rows)
 except (ValueError,KeyError):pass
 else:raise AssertionError("Malformed artifact accepted")
 checks["malformed_artifact_fails_closed"]=True
 result={"kind":"independent_sharded_reader_static_inventory_and_resource_preflight","passed":all(checks.values()),
  "checks":checks,"reader_sha256":hashlib.sha256(p["reader"].encode()).hexdigest(),
  "base_reader_sha256":hashlib.sha256(p["base"].encode()).hexdigest(),
  "request_sha256":reader.REQUEST_SHA,"manifest_sha256":profile["manifest_sha256"],
  "actual_complete_artifact_not_yet_available":True,"synthetic_controls_are_not_proof_acceptance":True,
  "lean_kernel_run":False,"official_checked":False,"full_root_accepted":False,"publication_ready":False}
 print(json.dumps(result),flush=True)
