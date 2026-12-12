#!/usr/bin/env python3
"""Read-only source/trace-shape review. Does not evaluate Lean or validate a refutation."""
from pathlib import Path
import hashlib,json,re

P=Path(__file__).resolve().parent
SESSION="sess-20261211-2255-82f0"
def fp(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),
  "git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def js(n):return json.loads((P/n).read_bytes())
def put(n,v):(P/n).write_bytes((json.dumps(v,indent=2,ensure_ascii=False)+"\n").encode())
def nat(t):return int(t,16)if t.startswith("0x")else int(t)

def main():
 manifest=js("source-manifest.reference.json")
 assert fp((P/"source-manifest.reference.json").read_bytes())["git_blob"]=="cf4104b779a93cf57abd5cc91b1c66cc6ad5141a"
 rows={r["id"]:r for r in manifest["files"]}
 proto=js("prototype-request.reference.json")
 assert fp((P/"prototype-request.reference.json").read_bytes())["sha256"]=="473671400b87820154750531678bc2e333a513cd5df1ebf9167b561ddec4f9e7"
 root=proto["stages"][0];root_ns=root["module"].replace("OMAReductions.","OMA.",1)
 ids=["reduction03","reduction05","leaf12"];inspections=[];texts={}
 for ident in ids:
  row=rows[ident];b=(P/"originals"/(ident+".lean")).read_bytes()
  assert fp(b)=={k:row[k]for k in ["bytes","sha256","git_blob"]}
  t=b.decode();texts[ident]=t
  assert re.findall(r"^import ([A-Za-z0-9_.]+)\s*$",t,re.M)==row["imports"]
  assert t.count("/-!")==0
  start=t.index("/-");end=t.index("-/",start)+2
  # A hypothetical byte inverse is described only; no repaired source is written.
  modeled=b[:start+2]+b"!"+b[start+2:]
  assert modeled.replace(b"/-!",b"/-",1)==b
  inspections.append({"id":ident,"original_row":row,"local_path":"originals/"+ident+".lean",
    "actual":fp(b),"module_docstrings":0,"credit_header":t[start:end],
    "hypothetical_doc_marker_insertion":{"offset":start+2,"inserted_byte":"!",
      "modeled_bytes":len(modeled),"modeled_sha256":hashlib.sha256(modeled).hexdigest(),
      "not_written_as_a_proof_source":True,"inverse_exact":True}})
 quad=texts["reduction03"];mid=texts["reduction05"];leaf=texts["leaf12"]
 qprivate=quad[quad.index("private def "):quad.index("def H1")]
 mprivate=mid[mid.index("private def "):mid.index("def H1")]
 assert qprivate==mprivate
 hypotheses={}
 for ident,t in [("reduction03",quad),("reduction05",mid)]:
  hs=[{"name":n,"range":[int(lo),int(hi)]}for n,lo,hi in re.findall(
   r"^def (H\d+) : Prop := ∀ i : Nat, (\d+) ≤ i → i < (\d+) → RawRefuted i",t,re.M)]
  assert len(hs)==rows[ident]["hypothesis_count"]
  hypotheses[ident]=hs
 assert [h["range"]for h in hypotheses["reduction03"]]==[[256,366],[366,376],[376,434],[434,512]]
 assert [h["range"]for h in hypotheses["reduction05"]]==[[366,371],[371,373],[373,376]]
 assert "have alternatives : i = 373 ∨ i = 374 ∨ i = 375 := by omega" in leaf
 assert "rcases alternatives with rfl | rfl | rfl" in leaf
 expected_ns=re.escape(root_ns)
 calls=re.findall(r"have t(\d+) := "+expected_ns+
  r"\.trace_extend (\d+) (\d+) table(\d+) block(\d+)_(\d+) t(\d+) \(by decide \+kernel\)",leaf)
 finals=re.findall(r"exact "+expected_ns+
  r"\.trace_finalize (\d+) (\d+) table(\d+) t(\d+) \(by decide \+kernel\)",leaf)
 assert len(calls)==68 and len(finals)==3
 prior={c["index"]:c for c in js("prior-audit.reference.json")["cases"]}
 case_records=[]
 for case in [373,374,375]:
  blockdefs=re.findall(r"private def block"+str(case)+r"_(\d+)\s*:\s*List Nat\s*:=\s*\[(.*?)\]",leaf,re.S)
  blocks=[]
  for idx,body in blockdefs:
   tokens=[x.strip()for x in body.split(",")if x.strip()]
   assert all(re.fullmatch(r"0x[0-9a-fA-F]+|\d+",x)for x in tokens)
   blocks.append((int(idx),[nat(x)for x in tokens]))
  assert [i for i,_ in blocks]==list(range(len(blocks)))
  assert all(0<len(v)<=32 for _,v in blocks)
  section=leaf[leaf.index("private def table"+str(case)):leaf.index("private def block"+str(case)+"_0")]
  pairs=re.findall(r"if j = (\d+) then \((0x[0-9a-fA-F]+|\d+), (0x[0-9a-fA-F]+|\d+)\)",section)
  assert [int(j)for j,_,_ in pairs]==list(range(len(pairs)))
  selected=[tuple(map(int,c))for c in calls if int(c[1])==case]
  assert len(selected)==len(blocks)
  offset=9552
  for idx,(c,(_,words))in enumerate(zip(selected,blocks)):
   new,actual_case,start,table_case,block_case,block_idx,old=c
   assert (new,actual_case,start,table_case,block_case,block_idx,old)==(
    idx+1,case,offset,case,case,idx,idx)
   offset+=len(words)
  final=next(tuple(map(int,f))for f in finals if int(f[0])==case)
  assert final==(case,offset-1,case,len(blocks))
  assert leaf.count(root_ns+".trace_start "+str(case)+" table"+str(case))==1
  assert leaf.count(root_ns+".refuted_iff_raw "+str(case)+" _ _ (by rfl) (by rfl)).mp")==1
  r={"index":case,"blocks":len(blocks),"words":sum(len(x)for _,x in blocks),
    "table_chunks":len(pairs),"first_trace_id":9552,"final_empty_id":offset-1,
    "kernel_computational_goals":len(blocks)+1,
    "max_instruction_word_bits":max(x.bit_length()for _,v in blocks for x in v),
    "max_packed_table_integer_bits":max(nat(x).bit_length()for _,a,b in pairs for x in [a,b]),
    "block_word_counts":[len(x)for _,x in blocks],
    "source_call_dependency_and_offsets_exact":True}
  assert r["blocks"]==prior[case]["blocks"]and r["words"]==prior[case]["words"]
  assert r["table_chunks"]==prior[case]["chunks"]and r["final_empty_id"]==prior[case]["final_id"]
  case_records.append(r)
 assert leaf.count("(by decide +kernel)")==71
 assert sum(c["words"]for c in case_records)==2119
 types=[proto["audit"]["examples"][0]]
 for ident in ids:
  r=rows[ident];ns=(r["module"]or"").replace("OMAReductions.","OMA.",1)
  assumptions=[ns+".H"+str(i)for i in range(1,r["hypothesis_count"]+1)]
  types.append({"type":" → ".join(assumptions+[r["target"]]),"term":r["theorem"]})
 names=proto["audit"]["axiom_names"][:5]+[rows[i]["theorem"]for i in ids]
 assert len(names)==len(set(names))==8
 report={
 "session":SESSION,"status":"READ_ONLY_PREFLIGHT_NO_CLAIM_NO_ACCEPTANCE",
 "source_snapshot":"b6e1c930043bbd5dbd883a7db46735e5ce6b2135",
 "scope":"Only the three existing reduction03/reduction05/leaf12 sources and the read-only accepted prototype root; leaf12 covers373,374,375.",
 "sources":inspections,
 "input_manifest":{"path":"source-manifest.reference.json",**fp((P/"source-manifest.reference.json").read_bytes())},
 "root_prerequisite":{"source_path":root["source_path"],"source":{k:root[k]for k in ["bytes","sha256","git_blob"]},
  "read_only":True,"accepted_run":48938750033,"accepted_worker":"6e714464e24b10cc610fdd752cf16570c902bac6",
  "acceptance_audit_sha256":"7e504b04b396b9bbd3531932cb7ef30bac3c10589d2f04cf5630dff0c0a2d477",
  "release_checkpoint":"c8779bbdcb979291d27988e45f798efbb987db6b"},
 "public_scope":{"chain_ranges":[[0,990],[256,512],[366,376],[373,376]],
  "hypothesis_counts":[4,4,3,0],"hypotheses":hypotheses,
  "public_type_examples":types,"ordered_axiom_targets":names,
  "quadrant_transport":"Uses the canonical refuted_iff_raw equivalence backward, with two definitional equalities.",
  "intermediate_transport":"Uses definitionally identical private RawRefuted data; splits at371 and373.",
  "private_data_prefix_equal":fp(qprivate.encode()),
  "leaf_transport":"Omega gives the exact373/374/375 disjunction; each branch uses refuted_iff_raw forward and its original canonical trace.",
  "other_range_premises_remain_open":True},
 "actual_source_computational_inventory":{"cases":case_records,"trace_start_calls":3,
  "trace_extend_calls":68,"trace_finalize_calls":3,"decide_kernel_goals":71,
  "table_chunks":35,"instruction_words":2119,
  "all_trace_block_names_offsets_and_dependencies_match":True,
  "comparison_with_existing_static_audit":True,
  "does_not_assert_computational_equalities_true":True},
 "source_size":{"three_original_sources":661601,"chain_with_original_root":992153,
  "chain_with_accepted_root_and_hypothetical_three_doc_markers":992157,
  "largest_original_file":463601,"largest_hypothetical_doc_repaired_file":463602,
  "stock_per_file_cap":524288,"largest_file_headroom_after_hypothetical_docs":60686},
 "doc_only_preparation":{
  "observed":"All three source headers use ordinary credit comments and have no module docstring.",
  "future_change":"After a fresh narrow claim, insert only one ! in each leading credit-block marker in separate owned copies; preserve all code/data/credit bytes.",
  "source_files_changed_this_review":0,
  "lexical_caution":"The preserved credit sentence says No external computation is an axiom. A raw token regex is not a declaration check."},
 "future_bounded_gate":{
  "source_inventory":["root","quadrant","intermediate","leaf"],"source_kinds":["reduction","reduction","reduction","step"],
  "hypothesis_inventory":[4,4,3,0],"stock_acceptances":4,
  "strict_compiler_fresh_kernel_pairs":5,"public_type_examples":4,"ordered_named_axiom_reports":8,
  "raw_commands_if_complete":14,"canonical_ancestors":6,"trusted_upstream_files":98,
  "important_difference_from_Case255":"The quadrant has4 premises instead of2; the leaf proves3 cases instead of1. Scope, exact types and source bindings must reflect both differences.",
  "ancestor_rule":"Every preceding source is an actual ancestor; canonical+introduced[:-1] remains valid for this linear chain.",
  "launch_conditions":["Fresh narrow ownership/registry read, atomic claim and readback",
   "Independently reviewed exact source/header changes and bound gate",
   "Actual Case255 PASS independently authenticated","Immutable source/request readback and coordinator activation"],
  "must_preserve":proto["execution"]},
 "time_and_memory_risk":{
  "measured_canonical_timing_for_these_sources":None,
  "reason_for_probe":"Case373 is the deepest single case in the saved static audit;47 sequential extension checks plus finalization,1499 words,24 table chunks.",
  "additional_work":"Cases374 and375 add21 extensions and2 finalizations; the complete leaf has71 genuine decide+kernel goals.",
  "integer_sizes":"The largest actual instruction word is3831bits; packed table literals reach19812bits. These are source-data measurements, not runtime estimates.",
  "comparison":"Case255 has9 words and2 computational goals; this leaf has2119 words and71 goals. Shared ancestry, large-integer reductions and dependency depth prevent a justified linear wall-time prediction.",
  "budget":"Keep original1800-second native per-command,3600-second stock outer and18000-second driver limits; preserve16GiB swap/resource preparation. Capture the first actual failure rather than relax gates.",
  "disk":"Use one disposable hosted runner for the bounded chain; retain exact raw results, stream object hashes, and avoid local Lean/runtime/object extraction."},
 "preserved_attribution":"All original header text and all n2xr/l8f5/3823/7759/A639/W9061580/W9061629 and other source-level credit are unchanged.",
 "limits":{"no_Lean":True,"no_refutation_or_generator_execution":True,"no_Git_mutations":True,
  "no_source_edit":True,"no_claim":True,"no_CI":True,"Case255_sources_and_gate_unchanged":True,
  "all_990_canonical_leaves_proved":False,"registered_H2_proved":False,"root_problem_proved":False}}
 put("preflight-report.json",report)
 files=sorted(x for x in P.rglob("*")if x.is_file()and x.name!="staging-manifest.json")
 put("staging-manifest.json",{"session":SESSION,"status":"READ_ONLY_THREE_SOURCE_PREFLIGHT",
  "files":[{"path":str(x.relative_to(P)),**fp(x.read_bytes())}for x in files]})
 print(json.dumps({"report":fp((P/"preflight-report.json").read_bytes()),
  "manifest":fp((P/"staging-manifest.json").read_bytes()),"files":len(files),
  "total_bytes":sum(x.stat().st_size for x in files),"kernel_goals_observed":71,
  "formal_acceptance_claimed":False},indent=2))
if __name__=="__main__":main()

