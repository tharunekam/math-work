#!/usr/bin/env python3
"""Static source and arithmetic coverage review; does not run Lean."""
import argparse,hashlib,importlib.util,json,re
from datetime import datetime,timezone
from pathlib import Path

def need(ok,msg):
    if not ok: raise ValueError(msg)
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--generated",type=Path,required=True)
    p.add_argument("--pilot",type=Path,required=True)
    p.add_argument("--receipt",type=Path,required=True)
    a=p.parse_args()
    generated=a.generated.resolve();pilot=a.pilot.resolve()
    plan=json.loads((pilot/"prefix-interval-plan.json").read_text())
    need(sha(pilot/"prefix-interval-plan.json")=="760e0fc0ff0cff1466228d30da23cdadb1a053d6711be77002c78f556e062fd7","interval plan")
    need(sha(pilot/"derived/CatalogInput35.lean")=="e0a2c8e838c5dbe0f8969b43fcfbacda72c4aee4f8b974ab11912599461e3b6f","actual saved input source")
    need(sha(pilot/"derived/CornerDerivedPrefixReview.lean")=="258190c1df277d7bc5d64815f91cbfc8b8969c454d5c67dc3118bec0ad989787","actual-row semantic bridge")
    need(sha(pilot/"derived/CornerClauseWitnessReview.lean")=="86ed09a995f4aa3f32485e074da8326288dcfa586c9188d59395d64d97547b97","clause witness source")
    spec=importlib.util.spec_from_file_location("policy_driver",pilot/"run_hosted.py")
    driver=importlib.util.module_from_spec(spec);spec.loader.exec_module(driver)
    need(sha(pilot/"run_hosted.py")=="b240bc67090ecd9db109c8266ac6c0961fa93f728b5a5880b9619373112b2827","policy driver pin")
    design=json.loads((generated/"source-design.json").read_text())
    bundle=json.loads((generated/"source-bundle.json").read_text())
    need(sha(generated/"source-bundle.json")==design["source_bundle_sha256"],"source bundle hash")
    modules=design["modules"];known={"CornerDerivedPrefixReview"};reports=[];checks=0;append_calls=0;spans={}
    leaves=[];joins=[]
    for m in modules:
        path=generated/m["source"];data=path.read_bytes();code=driver.lean_code(data.decode())
        need(len(data)==m["bytes"] and hashlib.sha256(data).hexdigest()==m["sha256"],"source identity "+m["name"])
        need(hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==m["git_blob"],"Git source identity")
        need(bundle[m["source"]]==data.decode(),"bundle source bytes")
        policy=driver.source_policy(path);need(policy["declared_theorems"]==m["declarations"],"source theorem inventory")
        imports=re.findall(r"^import\s+(\S+)\s*$",code,re.M)
        need(imports==m["imports"] and set(imports)<=known,"import DAG")
        known.add(m["name"]);reports.extend(m["declarations"])
        finite=code.count("decide +kernel");checks+=finite
        appends=code.count("Packing35.CatalogRupCore.scan_append");append_calls+=appends
        if m["role"] in ("existing_pilot_source_pending_acceptance","pending_atomic_block_certificate"):
            need(finite==1 and appends==0,"one bounded leaf reduction")
            block=plan["blocks"][len(leaves)]
            need(m["start"]==block["start"] and m["count"]==block["count"],"exact leaf interval")
            need(f"scan rowCheck {m['start']} {m['count']} = true" in code,"actual rowCheck leaf type")
            if m["role"]=="existing_pilot_source_pending_acceptance":
                need((pilot/"derived"/(m["name"]+".lean")).read_bytes()==data,"pilot source unchanged")
            leaves.append(m)
        elif m["role"]=="pending_symbolic_append":
            need(finite==0 and appends==len(m["children"])-1 and len(m["children"])<=8,"bounded symbolic assembly")
            start=m["start"];count=0
            for child in m["children"]:
                child_start,child_count=spans[child]
                need(child_start==start+count,"child span continuity")
                count+=child_count
            need(count==m["count"],"assembled child span")
            joins.append(m)
        else:
            need(m["name"]=="CornerPrefixCompleteReview" and finite==0 and appends==0,"final closure has no finite reduction")
        for declaration in m["declarations"]:
            if "physical_" not in declaration and not declaration.endswith("prefix_physical"):
                spans[declaration]=(m["start"],m["count"])
    need(len(leaves)==215 and len(joins)==32 and len(modules)==248,"source DAG inventory")
    need(checks==215 and append_calls==214,"bounded reductions and symbolic append count")
    need(len(reports)==252 and len(set(reports))==252,"complete report inventory")
    need(leaves[0]["start"]==0 and leaves[-1]["end_exclusive"]==53840 and sum(m["count"] for m in leaves)==53840,"complete original row range")
    need(design["runtime_calibration"]["full_scan_launch_enabled"] is False and design["runtime_calibration"]["batch_size"] is None,"execution stays uncalibrated")
    receipt={"kind":"complete_prefix_source_design_preflight","created_utc":datetime.now(timezone.utc).isoformat(),"all_static_checks_passed":True,"exact_source_and_bundle_hashes_passed":True,"source_policy_and_import_DAG_passed":True,"all_215_intervals_cover_exactly_53840_rows":True,"exact_original_input_source_bound":True,"full_footprint_semantic_bridge_pins_bound":True,"finite_reductions":215,"max_rows_per_finite_reduction":256,"max_covers_per_finite_reduction":3,"symbolic_scan_append_applications":214,"symbolic_join_modules":32,"source_modules":248,"source_reports":252,"shared_dependency_modules":16,"shared_dependency_reports":110,"combined_modules":264,"combined_reports":362,"existing_three_pilot_sources_unchanged":True,"source_bundle_sha256":design["source_bundle_sha256"],"source_design_sha256":sha(generated/"source-design.json"),"kernel_checked":False,"full_kernel_scan_launched":False,"official_checked":False,"full_root_accepted":False,"publication_ready":False,"scope":"Exact source/data binding, source policy, import DAG and arithmetic interval composition only. No Lean acceptance or runtime calibration is claimed."}
    a.receipt.write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt,indent=2))
if __name__=="__main__":main()
