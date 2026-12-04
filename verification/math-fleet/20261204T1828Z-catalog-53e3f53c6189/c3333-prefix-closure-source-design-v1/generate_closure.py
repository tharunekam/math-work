#!/usr/bin/env python3
"""Generate complete prefix proof sources and a symbolic assembly design.

This emits candidates only. It never invokes Lean or launches a workflow.
"""
from __future__ import annotations
import argparse, hashlib, json
from pathlib import Path

PLAN_SHA = "760e0fc0ff0cff1466228d30da23cdadb1a053d6711be77002c78f556e062fd7"
ROW_NS = "Packing35.CornerDerivedPrefixReview"
JOIN_NS = "Packing35.CornerPrefixClosureReview"
CORE = "Packing35.CatalogRupCore"
INPUT_SHA = "e0a2c8e838c5dbe0f8969b43fcfbacda72c4aee4f8b974ab11912599461e3b6f"
PILOT_PINS = {
    "CornerDerivedPrefixCoverProbeReview": "17697992bc92f80e64ebf423f6d1ffbef785cc7faa64262c819c5fecab34e561",
    "CornerDerivedPrefixInteriorProbeReview": "498167caa81ac2a15bbe1933441daac164f01f4feb52248b3dd7b8fed0bd218d",
    "CornerDerivedPrefixExteriorProbeReview": "86885fd260d109941e35b1903b59f4122d4e5099488f6dccd9c06c26a7140379",
}
FAN_IN = 8

def need(ok, message):
    if not ok:
        raise ValueError(message)
def sha(data):
    return hashlib.sha256(data).hexdigest()
def git_blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

def leaf_source(start, count):
    name = "checked_%05d" % start
    return f"""import CornerDerivedPrefixReview

/-! One bounded certificate for exact original saved clauses. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace {ROW_NS}

theorem {name} :
    CatalogRupCore.scan rowCheck {start} {count} = true := by
  decide +kernel

#print axioms {name}
end {ROW_NS}
"""

def combine(nodes):
    need(bool(nodes), "empty symbolic composition")
    if len(nodes) == 1:
        node=nodes[0]
        return node["theorem"],node["start"],node["count"],0
    cut=len(nodes)//2
    left,a,k,nl=combine(nodes[:cut])
    right,b,l,nr=combine(nodes[cut:])
    need(b==a+k, "symbolic append gap")
    term=(f"({CORE}.scan_append (p := {ROW_NS}.rowCheck) "
          f"(a := {a}) (k := {k}) (l := {l})\n"
          f"    {left}\n    {right})")
    return term,a,k+l,nl+nr+1

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--plan",type=Path,required=True)
    p.add_argument("--pilot-derived",type=Path,required=True)
    p.add_argument("--output",type=Path,required=True)
    a=p.parse_args()
    plan_bytes=a.plan.read_bytes()
    need(sha(plan_bytes)==PLAN_SHA,"frozen interval plan")
    plan=json.loads(plan_bytes)
    need(plan["prefix_rows"]==53840 and len(plan["blocks"])==215,"complete prefix bounds")
    a.output.mkdir(parents=True,exist_ok=False)
    (a.output/"derived").mkdir()
    sources={}
    modules=[]
    spans={}
    def emit(module, source, declarations, imports, role, start=None, count=None, children=None):
        data=source.encode()
        (a.output/"derived"/(module+".lean")).write_bytes(data)
        sources["derived/"+module+".lean"]=source
        entry={"name":module,"source":"derived/"+module+".lean","bytes":len(data),"sha256":sha(data),"git_blob":git_blob(data),"declarations":declarations,"imports":imports,"role":role}
        if start is not None:
            entry.update(start=start,count=count,end_exclusive=start+count)
        if children is not None:
            entry["children"]=children
        modules.append(entry)
        return entry
    cursor=0
    current=[]
    for b in plan["blocks"]:
        start,count=b["start"],b["count"]
        need(start==cursor and 0<count<=256 and b["covers"]<=3,"bounded contiguous leaf")
        cursor=start+count
        name="checked_%05d"%start
        theorem=ROW_NS+"."+name
        if b.get("pilot_module"):
            module=b["pilot_module"]
            source=(a.pilot_derived/(module+".lean")).read_text()
            need(sha(source.encode())==PILOT_PINS[module],"exact prior pilot source")
            declarations=[theorem,ROW_NS+".physical_%05d"%start]
            role="existing_pilot_source_pending_acceptance"
        else:
            module="CornerPrefixBlock%05dReview"%start
            source=leaf_source(start,count)
            declarations=[theorem]
            role="pending_atomic_block_certificate"
        emit(module,source,declarations,["CornerDerivedPrefixReview"],role,start,count)
        node={"module":module,"theorem":theorem,"start":start,"count":count,"end_exclusive":cursor}
        current.append(node);spans[theorem]=(start,count)
    need(cursor==53840,"all original input indices covered")
    leaf_nodes=list(current)
    level=0
    append_count=0
    assembly_counts=[]
    while len(current)>1:
        following=[]
        for offset in range(0,len(current),FAN_IN):
            group=current[offset:offset+FAN_IN]
            if len(group)==1:
                following.append(group[0])
                continue
            group_index=offset//FAN_IN
            module=f"CornerPrefixJoinL{level:02d}G{group_index:03d}Review"
            name=f"joined_l{level:02d}_g{group_index:03d}"
            term,start,count,applications=combine(group)
            append_count+=applications
            theorem=JOIN_NS+"."+name
            imports=[n["module"] for n in group]
            source=("".join("import "+n+"\n" for n in imports)
              +f"\nnamespace {JOIN_NS}\n\n"
              +f"theorem {name} :\n    {CORE}.scan {ROW_NS}.rowCheck {start} {count} = true := by\n"
              +f"  exact {term}\n\n#print axioms {name}\nend {JOIN_NS}\n")
            emit(module,source,[theorem],imports,"pending_symbolic_append",start,count,[n["theorem"] for n in group])
            node={"module":module,"theorem":theorem,"start":start,"count":count,"end_exclusive":start+count}
            following.append(node);spans[theorem]=(start,count)
        assembly_counts.append(sum(1 for m in modules if m["role"]=="pending_symbolic_append" and m["name"].startswith(f"CornerPrefixJoinL{level:02d}")))
        current=following
        level+=1
    root=current[0]
    need(root["start"]==0 and root["count"]==53840 and append_count==214,"symbolic complete root")
    final=f"""import {root["module"]}

open OMA.S_oeis_a214294 Std.Sat
namespace {JOIN_NS}

theorem prefix_checked :
    {CORE}.scan {ROW_NS}.rowCheck 0 53840 = true := by
  exact {root["theorem"]}

theorem prefix_physical {{F : Family}} (packing : IsPacking 35 F)
    (b : Nat → Bool)
    (same : ∀ v, v < 1442 → b v = CornerIncidenceReview.physical F v)
    (i : Nat) (bound : i < 53840) :
    ({ROW_NS}.inputRow i).eval b = true := by
  exact {ROW_NS}.scan_physical packing 0 53840 prefix_checked
    b same i (Nat.zero_le i) bound

#print axioms prefix_checked
#print axioms prefix_physical
end {JOIN_NS}
"""
    emit("CornerPrefixCompleteReview",final,[JOIN_NS+".prefix_checked",JOIN_NS+".prefix_physical"],[root["module"]],"pending_complete_symbolic_closure",0,53840)
    need(len(modules)==248 and len([m for m in modules if m["role"]=="pending_symbolic_append"])==32,"module design inventory")
    names=[d for m in modules for d in m["declarations"]]
    need(len(names)==252 and len(set(names))==252,"closed source theorem inventory")
    graph={m["name"]:m for m in modules}
    visited={"CornerDerivedPrefixReview"}
    for m in modules:
        need(set(m["imports"])<=visited,"source import topology")
        visited.add(m["name"])
    bundle=json.dumps(sources,indent=2)+"\n"
    (a.output/"source-bundle.json").write_text(bundle)
    design={
      "kind":"complete_prefix_source_design","version":1,"input_module_sha256":INPUT_SHA,
      "interval_plan_sha256":PLAN_SHA,"prefix_rows":53840,"leaf_blocks":215,
      "finite_reduction_rows_max":256,"finite_reduction_covers_max":3,
      "external_lean_witness_trie":False,
      "symbolic_assembly":{"fan_in_max":FAN_IN,"level_module_counts":assembly_counts,"modules":32,"scan_append_applications":append_count,"root":root,"whole_prefix_boolean_reduction":False},
      "source_modules":len(modules),"source_theorems":len(names),
      "existing_pilot_modules":3,"existing_pilot_theorems":6,
      "new_modules_after_successful_pilot":245,"new_theorems_after_successful_pilot":246,
      "shared_dependency_modules":16,"shared_dependency_theorems":110,
      "combined_modules":264,"combined_theorems":362,
      "source_bundle_bytes":len(bundle.encode()),"source_bundle_sha256":sha(bundle.encode()),
      "modules":modules,
      "final_statements":{"prefix_checked":JOIN_NS+".prefix_checked","prefix_physical":JOIN_NS+".prefix_physical","valuation_contract":"Arbitrary b agreeing with physical F below1442","input_satisfaction_hypothesis":False},
      "runtime_calibration":{"prior_pilot_runs":[47423807134,47425535031],"pilot_status":"v1 and v2 stopped at process RSS guards before every new proof; v3 charged-memory retry prepared","v3_ready_manifest_blob":"1feb0c402ced208e97ed9fe31bd85531c0fd4200","prefix_block_granularity_evidence_from_failed_runs":False,"full_scan_launch_enabled":False,"parallel_compiles":1,"hard_memory":"6g","memory_guard_mode":"cgroup_v2_memory_current_bytes","charged_memory_abort_bytes":6041600000,"process_rss_guard_enabled":False,"block_seconds":180,"batch_size":None,"full_job_count":None,"estimated_full_duration":None,"reason":"Full runner batching awaits actual accepted v3 block wall-time and charged-memory results; no proof batch changed from monitor failures."},
      "kernel_checked":False,"full_kernel_scan_launched":False,"official_checked":False,"full_root_accepted":False,"publication_ready":False}
    (a.output/"source-design.json").write_text(json.dumps(design,indent=2)+"\n")
    print(json.dumps({k:v for k,v in design.items() if k not in ("modules","final_statements")},indent=2))
if __name__=="__main__":
    main()
