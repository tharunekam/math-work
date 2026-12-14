#!/usr/bin/env python3
"""Authenticate a genuine successful full-D2 shard receipt without object bodies."""
import argparse,hashlib,json,re,stat,sys,zipfile
from pathlib import Path
sys.dont_write_bytecode=True

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--root",type=Path,required=True)
    p.add_argument("--shard",choices=[f"s{i:02d}" for i in range(24)],required=True)
    p.add_argument("--plan",type=Path,default=Path("/workspace/scratch/6742f7bf4cd6/full-d2-plan-01/plan.json"))
    a=p.parse_args()
    # Pin review code independently before importing its authentication functions.
    plan_path=a.plan.resolve();plan_raw=plan_path.read_bytes()
    assert hashlib.sha256(plan_raw).hexdigest()=="ba1646ba52be9932e228d96f3fbf904af268d1d9c1cb90b33037f8cb4a9d38d4"
    raw_plan=json.loads(plan_raw)
    adapter_root=Path("/workspace/scratch/6742f7bf4cd6/runtime-audit-full-run-49250059132/control/verification/erdos128/session-46fb/shards/full-d2").resolve()
    harness_root=(adapter_root.parent.parent/"harness").resolve()
    def independently_bound(path,row):
        data=path.read_bytes()
        binding={"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),
                 "git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+bytes([0])+data).hexdigest()}
        assert binding=={key:row[key] for key in ("bytes","sha256","git_blob")}
        return {"path":str(path),**binding}
    adapter_matches=[x for x in raw_plan["adapter_files"] if x["path"].endswith("/bundles.py")]
    assert len(adapter_matches)==1
    reviewer_bindings=[independently_bound(adapter_root/"bundles.py",adapter_matches[0])]
    expected_harness={}
    for entry in raw_plan["harness_files"]:
        name=Path(entry["path"]).name;assert name not in expected_harness
        expected_harness[name]=entry
        reviewer_bindings.append(independently_bound(harness_root/name,entry))
    assert {"common.py","schema.py","run.py","contracts.py","pins.json","originals.json","compact14.json"} <= set(expected_harness)
    sys.path.insert(0,str(adapter_root))
    import bundles as B
    assert Path(B.__file__).resolve()==adapter_root/"bundles.py"
    loaded_harness_modules=[]
    for name in ("common","schema","run","contracts"):
        module=sys.modules[name];path=Path(module.__file__).resolve()
        assert path==harness_root/(name+".py")
        loaded_harness_modules.append({"module":name,**independently_bound(path,expected_harness[name+".py"])})
    root=a.root.resolve();zip_path=root/"artifact.zip";meta=B.read_json(root/"artifact-metadata.json")
    artifact=meta["artifact"];job=meta["job"];run=meta["run"]
    assert run["id"]==49250059132 and run["run_attempt"]==1 and run["head_sha"]=="557df7a130380f9fa441082580f8239fcf2c6bf9"
    assert run["path"].split("@")[0]==".github/workflows/erdos128-d2-full-session-46fb.yml"
    assert job["run_id"]==run["id"] and job["name"]=="shards ("+a.shard+")"
    assert job["status"]=="completed" and job["conclusion"]=="success"
    assert artifact["workflow_run"]["id"]==run["id"] and artifact["workflow_run"]["head_sha"]==run["head_sha"]
    assert artifact["name"]=="e12846fulld2-receipt-"+a.shard+"-49250059132-1" and artifact["expired"] is False
    assert 0<artifact["size_in_bytes"]<100_000_000 and re.fullmatch("sha256:[a-f0-9]{64}",artifact["digest"])
    raw=zip_path.read_bytes();assert len(raw)==artifact["size_in_bytes"] and "sha256:"+hashlib.sha256(raw).hexdigest()==artifact["digest"]
    adapter_path=Path(__file__).resolve().parent/"memory_evidence.py"
    adapter_expected={"bytes":6546,"sha256":"d6e826ab468c26e4405e91ca510aa2a47a126ff62de3870661a726ac88f4db01",
                      "git_blob":"d591da4581f19c03f62ca2cab490b64270bafe04"}
    adapter_binding=independently_bound(adapter_path,adapter_expected)
    sys.path.insert(0,str(adapter_path.parent))
    import memory_evidence as memory_module
    assert Path(memory_module.__file__).resolve()==adapter_path.resolve()
    assert independently_bound(Path(memory_module.__file__).resolve(),adapter_expected)==adapter_binding
    with memory_module.MemoryEvidence(B,zip_path,root/"memory-evidence-not-on-disk") as memory:
        target=memory.root
        member_bindings=memory.member_bindings
        assert plan_path.read_bytes()==plan_raw
        plan=B.validate_plan(raw_plan);spec=B.shard_spec(plan,a.shard)
        bundle=B.read_json(target/"bundle.json")
        identity={"run_id":"49250059132","run_attempt":"1","control_commit":run["head_sha"],"workspace":"/home/runner/work/math-work/math-work"}
        assert bundle["kind"]=="E128_D2_FULL_CHECKED_OBJECT_BUNDLE" and bundle["identity"]==identity and bundle["shard_id"]==a.shard
        assert bundle["plan"]==B.binding(plan_path) and bundle["leaf_ids"]==spec["leaf_ids"] and len(bundle["leaf_ids"])==53
        assert bundle["reserved_guard_audit_objects_exported"] is False and bundle["whole_domain_binding"] is False
        assert bundle["full_D2_donor_proved"] is False and bundle["registered_stock_verdict"] is None
        entries=bundle["receipt_files"];paths=[x["path"] for x in entries]
        assert len(paths)==len(set(paths)) and B.all_files(target)==sorted(paths+["bundle.json","receipt-SHA256SUMS"])
        for entry in entries:B.require_binding(B.file_at(target,entry["path"]),entry)
        index="".join(B.binding(B.file_at(target,p))["sha256"]+"  "+p+"\n" for p in B.all_files(target) if p!="receipt-SHA256SUMS")
        assert B.file_at(target,"receipt-SHA256SUMS").read_bytes()==index.encode()
        B.require_binding(target/"plan.json",B.binding(plan_path))
        for entry in plan["harness_files"]+plan["adapter_files"]:B.require_binding(B.file_at(target,"control/"+entry["path"]),entry)
        checked=B.authenticate_proof(target/"evidence",plan,spec,identity)
        assert checked==bundle["authentication"] and checked["strict_compile_kernel_pairs"]==68 and checked["named_axiom_targets"]==404
        runtime=B.read_json(target/"evidence/runtime.json")
        env=B.authenticate_environment(target/"environment",runtime);assert env==bundle["environment_authentication"]
        source=B.authenticate_materialization(target/"source-materialization",plan,identity);assert source==bundle["source_materialization"]
        assert [x["module"] for x in bundle["objects"]]==spec["exports"]
        for obj in bundle["objects"]:assert B.bound(obj)==checked["objects"][obj["module"]]
        report={"schema_version":1,"session_id":"sess-20261214-0605-46fb","status":"SHARD_GATES_PASSED_RECEIPT_AUTHENTICATED",
            "shard_id":a.shard,"identity":identity,"artifact":artifact,"job_id":job["id"],"zip":B.binding(zip_path),
            "plan":B.binding(plan_path),"bundle":B.binding(target/"bundle.json"),"leaf_ids":bundle["leaf_ids"],
            "leaf_count":53,"strict_compile_kernel_pairs":68,"named_axiom_targets":404,
            "proof_authentication":checked,"environment_authentication":env,"source_materialization":source,
            "member_bindings":member_bindings,"memory_transport":memory.summary,"memory_adapter":adapter_binding,"receipt_index":B.binding(target/"receipt-SHA256SUMS"),
            "object_body_downloaded":False,"object_body_rehashed":False,"object_import_authentication_deferred_to_final_assembly":True,
            "object_metadata_matches_checked_raw_receipt":True,"whole_domain_binding":False,
            "full_D2_donor_proved":False,"full_Erdos128_proved":False,"registered_stock_verdict":None,
            "verified_loaded_review_sources":reviewer_bindings,"loaded_harness_modules":loaded_harness_modules,
            "authenticator":B.binding(Path(__file__)),"parser_sources":[{"path":str(x),**B.binding(x)} for x in [Path(B.__file__),B.HARNESS/"common.py",B.HARNESS/"schema.py",B.HARNESS/"run.py"]]}
        out=root/"receipt-authentication.json";assert not out.exists();out.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
        print(json.dumps({"status":report["status"],"shard_id":a.shard,"report":B.binding(out),"zip":B.binding(zip_path),
            "leaf_count":53,"pairs":68,"named_targets":404,"members":len(member_bindings)}))
if __name__=="__main__":main()
