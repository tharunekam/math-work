#!/usr/bin/env python3
"""Freeze a read-only case255-chain handoff; no Lean, generator, Git, or remote writes."""
from pathlib import Path
import hashlib,json,re,collections

P=Path(__file__).resolve().parent
SESSION="sess-20261211-2255-82f0"
def fp(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),
  "git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def js(name):return json.loads((P/name).read_bytes())
def put(name,d):(P/name).write_bytes((json.dumps(d,indent=2,ensure_ascii=False)+"\n").encode())

def main():
 m=js("source-manifest.json");a=js("source-audit.json")
 assert fp((P/"source-manifest.json").read_bytes())["git_blob"]=="cf4104b779a93cf57abd5cc91b1c66cc6ad5141a"
 assert fp((P/"source-audit.json").read_bytes())["git_blob"]=="5e21014fb4bbde0ad50a9350eaa9bb2577d15833"
 files=m["files"];byid={r["id"]:r for r in files}
 bypath={r["path"]:r for r in files}
 reductions=[r for r in files if r["kind"]=="reduction"]
 leaves=[r for r in files if r["kind"]=="proof"]
 assert len(files)==52 and len(reductions)==16 and len(leaves)==36
 assert sum(r["bytes"]for r in files)==17205192 and max(r["bytes"]for r in files)==493034
 assert len({r["path"]for r in files})==52
 # The saved dependency auditor lists only the15 nonroot reducers.
 # Bind the four root ranges separately to the authenticated prototype contract.
 assert len(a["reductions"])==15 and byid["root"]["hypothesis_count"]==4
 root_namespace=byid["root"]["module"].replace("OMAReductions.","OMA.",1)
 expected={root_namespace+".H"+str(i+1):v for i,v in enumerate(
  [[0,256],[256,512],[512,768],[768,990]])}
 for r in a["reductions"]:
  module=bypath[r["path"]]["module"]
  assert len(r["hypotheses"])==bypath[r["path"]]["hypothesis_count"]
  for h in r["hypotheses"]:
   target=module.replace("OMAReductions.","OMA.",1)+"."+h["name"]
   assert target not in expected
   expected[target]=h["range"]
 providers={r["target"]:r for r in files if r["id"]!="root"}
 assert len(providers)==len(expected)==51 and set(providers)==set(expected)
 assert all(r["range"]==expected[t]for t,r in providers.items())
 indices=[i for r in leaves for i in range(*r["range"])]
 assert sorted(indices)==list(range(990))
 assert sorted(c["index"]for c in a["cases"])==list(range(990))
 assert sum(c["words"]for c in a["cases"])==64335
 assert sum(c["blocks"]for c in a["cases"])==2603
 assert sum(c["chunks"]for c in a["cases"])==1648
 selected=[byid[i]for i in ["reduction00","reduction02","leaf05"]]
 inspected=[]
 for row in selected:
  path="representatives/"+row["id"]+".lean";b=(P/path).read_bytes()
  assert fp(b)=={k:row[k]for k in ["bytes","sha256","git_blob"]}
  text=b.decode();assert text.count("/-!")==0
  assert re.findall(r"^import ([A-Za-z0-9_.]+)\s*$",text,re.M)==row["imports"]
  start=text.index("/-");end=text.index("-/",start)+2
  inspected.append({"id":row["id"],"local_path":path,"source":row,
   "source_binding":fp(b),"module_docstrings":0,
   "leading_attribution":text[start:end],
   "header_risk":"Same ordinary-comment form as the actual prototype module-docstring failure. No strict descendant failure has been observed yet."})
 put("case255-original-source-bindings.json",{
  "session":SESSION,"source_snapshot":"b6e1c930043bbd5dbd883a7db46735e5ce6b2135",
  "source_manifest":fp((P/"source-manifest.json").read_bytes()),"descendants":selected,
  "materialized_original_bytes":sum(r["bytes"]for r in selected),
  "proposed_prerequisite":{
   "source_path":"lemmas/E107Session82f0/Prototype/Root.lean",
   "bytes":330553,"sha256":"e75848b7f627a9191da6bddb32df06ed577527ff3f27bee609d4b94183befb08",
   "git_blob":"23633eec61ddbefaf8a9f7bc52de4dd4a019bf32",
   "use":"Read-only immutable prerequisite after authenticated complete prototype PASS."},
  "no_descendant_source_changes":True})
 ops=js("operations.CONTROL.8f53d1b8.json")
 target="Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2"
 assert "lefttosolve:"+target not in ops["tasks"]
 assert "sess-20261211-2304-n2xr"not in (P/"operations.CONTROL.8f53d1b8.json").read_bytes().decode()
 related={k:v for k,v in ops["tasks"].items()if "erdos107"in k.lower()}
 put("operations-relevant.json",related)
 native=js("prototype-activation-readback.json")
 assert native["commit"]=="6e714464e24b10cc610fdd752cf16570c902bac6"
 assert native["unchanged_controls"]["lemmas/E107CanonicalPacketN2xr"]=="15a7ac36b2fced8957e35b758213b8dbd9c476a3"
 assert native["unchanged_controls"]["verification/e107-reduced-9538/session-n2xr/canonical-packet"]=="4f071047365af8aabf83e6b8591e6af12ac95182"
 report={
 "session":SESSION,"scope":"Read-only preflight for three existing case255 descendants; full packet remains unclaimed by this session.",
 "observed_utc":"2026-12-12T05:54:57Z",
 "ownership":{"shared_head":native["commit"],
  "ledger_binding":fp((P/"SWARM_STATE.6e714464.md").read_bytes()),
  "full_packet_scope":"e107_canonical_full_990_packet_verification_n2xr",
  "recorded_owner":"sess-20261211-2304-n2xr",
  "full_scope_claim_utc":"2026-12-12T04:02:01.271Z",
  "full_scope_claim_commit":"93ec6202760120152118e42d61bd52c548853ea4",
  "latest_n2xr_ledger_checkpoint_preserving_full_scope":"2026-12-12T04:26:18Z",
  "latest_n2xr_shared_commit_utc":"2026-12-12T04:27:11Z",
  "recorded_full_run_launched":False,
  "operations":{"head":"8f53d1b8b103f27f387e492aa520cd2db4070947","revision":ops["revision"],
    "binding":fp((P/"operations.CONTROL.8f53d1b8.json").read_bytes()),
    "exact_target_task_present":False,"n2xr_owner_record_present":False},
  "fleet":{"head":"1d608f91f784e14a1c7eed4090067c745a44a67c","revision":1792,
    "previous_exact_body_blob":"e25c4a4e52e82a31bdee050509e23ccf631862fd",
    "head_unchanged_from_previous_body_review":True},
  "next_claim_boundary":"Coordinator must freshly recheck and atomically claim only the three existing descendants and their bounded chain verification. Prototype completion is a prerequisite; this audit grants no ownership."},
 "frozen_packet":{"source_manifest":fp((P/"source-manifest.json").read_bytes()),
  "source_manifest_path":"verification/e107-reduced-9538/session-n2xr/canonical-packet/source-freeze/source-manifest.json",
  "source_snapshot":"b6e1c930043bbd5dbd883a7db46735e5ce6b2135",
  "unchanged_current_source_tree":native["unchanged_controls"]["lemmas/E107CanonicalPacketN2xr"],
  "unchanged_current_evidence_tree":native["unchanged_controls"]["verification/e107-reduced-9538/session-n2xr/canonical-packet"],
  "current_tree_evidence":fp((P/"prototype-activation-readback.json").read_bytes()),
  "original_checkpoint":m["original_checkpoint"],"original_manifest":m["original_manifest"],
  "status":m["status"],"files":52,"reductions":16,"leaves":36,"bytes":17205192,
  "largest_file_bytes":493034,"unchanged_descendants":51,
  "prior_sole_root_repair":m["sole_source_change"],
  "full_packet_stock_checked":False,"full_packet_native_checked":False,
  "stock_overlap_note":"The full packet's original root equals the previously stock-accepted prototype root. This does not imply acceptance of the other51 files or any complete full-packet native gate."},
 "metadata_recomputed":{"provider_edges":51,"every_provider_matches_exact_parent_range":True,
  "case_coverage":[0,990],"indices_exactly_once":True,"case_records":990,
  "chunks":1648,"trace_extensions":2603,"trace_finalizations":990,"trace_words":64335,
  "source_bodies_reaudited_this_pass":3,
  "limits":"Whole-tree metadata relationships were recomputed. Only the three materialized descendants were rehashed/read; the previous full source audit is preserved as evidence, not rerun."},
 "representatives":inspected,
 "next_narrow_smoke":{"existing_prerequisite":"lemmas/E107Session82f0/Prototype/Root.lean",
  "descendant_ids":["reduction00","reduction02","leaf05"],
  "chain_ranges":[[0,990],[0,256],[163,256],[255,256]],
  "original_chain_source_bytes":532355,"original_descendant_bytes":201803,
  "hypothesis_counts":[4,2,3,0],
  "smallest_leaf":{"bytes":4055,"trace_words":9,"trace_extensions":1,"trace_finalizations":1},
  "meaning":"Exercises the additional private RawRefuted transport and a real singleton range proof; it proves case255 only, while the ancestor reductions retain their other premises.",
  "required_gate_inventory":{"stock_stages":4,"strict_compiler_fresh_kernel_pairs":5,
    "exact_type_examples":4,"ordered_named_axiom_reports":8,
    "original_canonical_ancestors":6},
  "source_repair_boundary":"After a separate claim, make only independently reviewed module-documentation marker changes in the three new owned descendant copies. Existing prototype Root stays read-only.",
  "launch_condition":"Actual complete prototype PASS independently authenticated, separate narrow claim/readback, source/harness/request independent review.",
  "flags_and_limits":"Preserve all existing strict flags, checker/runtime/tool pins, stock inner/outer limits,1800-second native command limit,18000-second driver budget and335-minute hosted job bound."},
 "planning_appendix":{
  "deep_second_probe":{"leaf_id":"leaf12","range":[373,376],"leaf_bytes":463601,
   "four_stage_chain_bytes":992153,"leaf_words":2119,
   "largest_case":{"index":373,"chunks":24,"blocks":47,"words":1499,"final_empty_id":11050},
   "status":"Planning only; no current claim or launch."},
  "natural_full_groups":js("computed-groups.json"),
  "group_count":11,"leaves_per_group":[3,4],
  "source_closure_bytes_range":[1482728,2441018],
  "execution_design":[
   "First authenticate the4-stage singleton chain, then a separately authorized bounded depth probe before choosing full grouping.",
   "Any eventual full gate must derive actual ancestor closures from the52-file manifest; introduced[:-1] is valid only on one linear chain.",
   "Verify each of the16 reduction and36 leaf sources by unchanged stock plus strict compiler/fresh kernel and exact type/standard axioms; common ancestors may be reused only as exact source-coherent authenticated objects.",
   "Keep each OMA.solution leaf audit in a separate import environment; all36 cannot be imported together.",
   "A global coverage receipt must account for exactly52 unique source paths and51 provider edges; duplicate common checks cannot stand in for missing leaves.",
   "Start with at most2 independent hosted workers; choose any later fan-out and leaf counts from measured smoke timings without relaxing per-command or total budgets."],
  "disk_plan":[
   "Keep the local preflight metadata and three representative sources only; no local Lean/Mathlib/runtime copy.",
   "Materialize only the requested immutable closure on each disposable hosted runner. Preserve original16GiB swap/resource preparation.",
   "Retain all raw successes and failures. Stream object-member hashes without extracting oleans locally.",
   "Allow at most one working artifact/object ZIP locally; check available space against actual artifact metadata before each download.",
   "Checkpoint exact original ZIP bytes and binding/raw evidence durably, then retire only verified recoverable owned caches after coordinator native readback.",
   "Do not assume source bytes bound object or peak-memory use: prior prototype ZIP was27,874,962B with64,176,223B expanded data and28 object members totaling28,837,776B."],
  "formal_scope_boundary":"Passing all file gates would close the verified packet obligations. Registered-parent closure, current upstream compatibility, and clean publication remain separate checked steps."},
 "risks":[
  "All three reviewed descendant headers lack module docs; root has the concrete identical strict linter failure. Remaining48 headers were not fetched or certified in this pass.",
  "A raw token regex would falsely flag the preserved attribution sentence containing the word axiom. Preserve comments; use real declaration/official lint and kernel/axiom checks.",
  "The currently validated3-stage inventory cannot silently become a52-file gate.",
  "Duplicate OMA.solution declarations require isolated leaf environments.",
  "Prior Init-only research receipts and static trace audits do not certify these genuine canonical imports.",
  "Long trace depth and fresh-kernel costs remain unmeasured for the full packet; do not launch all groups based solely on source sizes."],
 "actions":{"proof_edits":0,"Git_mutations":0,"new_claims":0,"new_CI_runs":0,
  "full_packet_generator_executed":False,"entire_52_source_packet_materialized":False,
  "optional_native_size_query":"Interrupted with exit130; metadata path list retained, no resulting source-tree size file."}}
 put("preflight-report.json",report)
 files=sorted(x for x in P.rglob("*")if x.is_file()and x.name!="staging-manifest.json")
 put("staging-manifest.json",{"session":SESSION,"status":"READ_ONLY_PREFLIGHT_FROZEN_NO_FULL_PACKET_CLAIM",
  "files":[{"path":str(x.relative_to(P)),**fp(x.read_bytes())}for x in files]})
 print(json.dumps({"report":fp((P/"preflight-report.json").read_bytes()),
  "source_bindings":fp((P/"case255-original-source-bindings.json").read_bytes()),
  "manifest":fp((P/"staging-manifest.json").read_bytes()),"files":len(files),
  "total_bytes":sum(x.stat().st_size for x in files)},indent=2))
if __name__=="__main__":main()

