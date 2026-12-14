#!/usr/bin/env python3
"""Freeze the exact24-shard full-d2 plan using the unchanged source freezer.

Writes only a new external output directory. No ref, checkout, proof, workflow
or active selector is modified. The archive-derived source must already exist
as content-addressed Git objects. Each request is an ordinary E128_D2_46FB
support request, including the assembly's full source closure.
"""
import argparse
import json
from pathlib import Path
import sys

sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
from bundles import (HERE,HARNESS,CONTROL,PREFIX,LEAVES,GROUPS,SHARDS,SEED,DOMAIN_BINDING,
    COMMON_OWN,COMMON_THEOREMS,LEAF_MODULES,NEW_MODULES,HARNESS_FILES,WORKFLOW,
    binding,bound,read_json,require,require_binding,byte_binding,validate_plan,validate_request)
from schema import originals,borrowed_dependencies
from common import Recorder,write_json
from materialize import decode_manifest

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repository",required=True,type=Path)
    p.add_argument("--output",required=True,type=Path)
    a=p.parse_args();repo=a.repository.resolve();out=a.output.resolve()
    require(not out.is_relative_to(repo) and not out.exists(),"New external plan output required")
    request_path=HERE/"source/request.json";source_request=read_json(request_path)
    source=source_request["derived_commit"];rec=Recorder(out)
    result={"status":"running","Lean_acceptance":False,"full_D2_donor_proved":False}
    try:
        _,tree,_=rec.run("source-tree",["git","rev-parse",source+"^{tree}"],cwd=repo,timeout=120)
        require(tree.decode().strip()==source_request["derived_tree"],"Materialized source tree differs")
        _,raw,_=rec.run("manifest",["git","show",source_request["base_commit"]+":"+
            source_request["manifest"]["path"]],cwd=repo,timeout=120)
        require(byte_binding(raw)==bound(source_request["manifest"]),"Original archive manifest differs")
        manifest,decoded,entries,total=decode_manifest(raw)
        assignments=manifest["shards"]
        require([x["id"] for x in assignments]==[f"s{i:02d}" for i in range(SHARDS)],"Frozen shard IDs differ")
        borrowed,_=borrowed_dependencies({"dependency_profile":"compact14_1a4f_054d3f13"})
        common=[x["module"] for x in originals()+borrowed]+COMMON_OWN
        def row(path,rel):
            return {"path":rel,**binding(path)}
        output_requests=out/"requests";output_requests.mkdir()
        requests={}
        for role in [x["id"] for x in assignments]+["assembly"]:
            spec=CONTROL+"/specs/"+role+".json";dest=output_requests/(role+".json")
            rec.run("freeze-"+role,["python3","-I",str(HARNESS/"freeze.py"),"--repository",str(repo),
                "--source-commit",source,"--spec",spec,"--output",str(dest)],cwd=repo,timeout=600)
            requests[role]=read_json(dest)
        source_controls={key:row(path,rel) for key,path,rel in (
            ("request",request_path,CONTROL+"/source/request.json"),
            ("commit_payload",HERE/"source/commit-payload.txt",CONTROL+"/source/commit-payload.txt"),
            ("materializer",HERE/"materialize.py",CONTROL+"/materialize.py"))}
        shards=[]
        for assignment in assignments:
            role=assignment["id"];ids=assignment["leaf_ids"]
            exports=common+[LEAF_MODULES[i] for i in ids]
            shards.append({"id":role,"leaf_ids":ids,"exports":exports,
                "structural_cost_proxy":assignment["structural_cost_proxy"],
                "request":row(output_requests/(role+".json"),CONTROL+"/requests/"+role+".json")})
        plan={"schema_version":1,"kind":"E128_D2_FULL_SHARDS","session_id":"sess-20261214-0605-46fb",
            "status":"unverified","scope":"full_d2_core","seed_path":SEED,"domain_binding":DOMAIN_BINDING,
            "source_commit":source,"source_tree":source_request["derived_tree"],
            "source_base_commit":source_request["base_commit"],"leaf_count":LEAVES,"branch_count":LEAVES-1,
            "group_count":GROUPS,"pins":binding(HARNESS/"pins.json"),"original_inputs":binding(HARNESS/"originals.json"),
            "compact14_inputs":binding(HARNESS/"compact14.json"),"common_modules":common,"common_theorems":COMMON_THEOREMS,
            "harness_files":[row(HARNESS/n,PREFIX+"/harness/"+n) for n in HARNESS_FILES],
            "adapter_files":[row(path,CONTROL+"/"+path.name) for path in sorted(HERE.glob("*.py"))],
            "source_materialization":source_controls,"generation_manifest":source_request["manifest"],
            "decoded_generation_manifest":source_request["decoded_manifest"],"shards":shards,
            "assembly":{"imported_modules":sorted(common+LEAF_MODULES),"new_modules":NEW_MODULES,
                "request":row(output_requests/"assembly.json",CONTROL+"/requests/assembly.json")},
            "workflow_path":WORKFLOW,"plan_path":CONTROL+"/plans/full-d2.json","whole_domain_binding":True,"full_D2_donor_proved":False,
            "registered_stock_verdict":None}
        validate_plan(plan)
        shared=None
        for spec in shards+[plan["assembly"]]:
            role=spec.get("id","assembly");request=requests[role]
            validate_request(plan,spec,request,assembly=role=="assembly")
            current=request["modules"][:len(common)]
            require(shared is None or current==shared,"Common source bytes differ across requests")
            shared=current
            for entry in request["modules"]:
                if entry["path"] in entries:
                    require(bound(entry)==bound(entries[entry["path"]]),"Request source differs from archive manifest")
            require(bound(request["contract"])==bound(entries[request["spec"]["contract_path"]]),
                    "Literal contract differs from archive manifest")
        write_json(out/"plan.json",plan)
        result.update(status="FROZEN_FULL_D2_PLAN_NOT_LEAN_CHECKED",plan=binding(out/"plan.json"),
            source_commit=source,source_tree=plan["source_tree"],shards=SHARDS,leaves=LEAVES,groups=GROUPS,
            shard_leaf_counts=[len(s["leaf_ids"]) for s in shards],common_modules=len(common),
            imported_union=len(plan["assembly"]["imported_modules"]),new_final_compile_kernel_pairs=len(NEW_MODULES)+1)
    except Exception as exc:
        result.update(status="failed",error=type(exc).__name__+": "+str(exc))
    finally:
        write_json(out/"build-result.json",result);rec.index()
    if result["status"]=="failed":raise SystemExit(result["error"])
    print(json.dumps(result,sort_keys=True))

if __name__=="__main__":main()

