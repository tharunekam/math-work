#!/usr/bin/env python3
"""Preserve full original D2 raw receipts without copying imported object bodies.

The final proof is reauthenticated before receipt packaging. All original
compiler/kernel stdout and stderr, source bytes, source/object hashes, runtime
records and authenticated shard-manifest references are retained. Only newly
compiled final objects go in the separate optional object artifact.
"""
import argparse
import json
from pathlib import Path
import sys

sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
from bundles import (validate_plan,read_json,github_identity,authenticate_proof,authenticate_environment,
    authenticate_materialization,authenticate_download,validate_bundle,binding,require,require_binding,
    file_at,all_files,empty_directory,copy_file,module_path,HARNESS,HERE)
from common import write_json

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ("plan","proof","environment","materialization","artifact-index","download-report","bundles","output","objects-output"):
        p.add_argument("--"+n,required=True,type=Path)
    a=p.parse_args();plan=validate_plan(read_json(a.plan));identity=github_identity()
    checked=authenticate_proof(a.proof,plan,plan["assembly"],identity,objects_root=a.proof/"objects",assembly=True)
    env_auth=authenticate_environment(a.environment,read_json(a.proof/"runtime.json"))
    source_auth=authenticate_materialization(a.materialization,plan,identity)
    download_auth=authenticate_download(a.artifact_index,a.download_report,a.bundles,plan,identity)
    verdict=read_json(a.proof/"verdict.json")
    require(verdict["download_authentication"]==download_auth and verdict["source_materialization"]==source_auth,
            "Final raw provenance differs from live imported bundles")
    union={}
    for shard in plan["shards"]:
        bundle=validate_bundle(a.plan,shard["id"],a.bundles/("receipt-"+shard["id"]),
            a.bundles/("objects-"+shard["id"]),identity)
        for entry in bundle["objects"]:
            if entry["module"] in union:require(union[entry["module"]]==entry,"Shared object binding differs")
            else:union[entry["module"]]=entry
    require([union[n] for n in sorted(union)]==verdict["imports"]["objects"],"Final imported union differs")
    out=empty_directory(a.output);objects=empty_directory(a.objects_output)
    for name in all_files(a.proof):
        if name.startswith("objects/") and not name.endswith(".lean"):continue
        dest="original-produced-SHA256SUMS" if name=="SHA256SUMS" else name
        copy_file(file_at(a.proof,name),out,"proof/"+dest)
    for src,prefix in ((a.environment,"environment/"),(a.materialization,"source-materialization/")):
        for name in all_files(src):copy_file(file_at(src,name),out,prefix+name)
    for entry in plan["harness_files"]+plan["adapter_files"]:
        src=HARNESS/Path(entry["path"]).name if "/harness/" in entry["path"] else HERE/Path(entry["path"]).name
        copy_file(src,out,"control/"+entry["path"])
    for shard in plan["shards"]:
        copy_file(a.bundles/("receipt-"+shard["id"])/"bundle.json",out,"shard-manifests/"+shard["id"]+".json")
    objmap={x["module"]:x for x in verdict["objects"]}
    new=plan["assembly"]["new_modules"]+["E128Expected46fb"]
    exports=[]
    for name in new:
        src=file_at(a.proof/"objects",module_path(name));require_binding(src,objmap[name])
        copy_file(src,objects,"objects/"+module_path(name));exports.append(objmap[name])
    write_json(objects/"manifest.json",{"kind":"E128_D2_FULL_NEW_FINAL_OBJECTS","identity":identity,
        "source_commit":plan["source_commit"],"objects":exports,"imported_objects_copied":False})
    files=[{"path":n,**binding(file_at(out,n))} for n in all_files(out)]
    write_json(out/"authenticated-receipt.json",{"schema_version":1,"kind":"E128_ORIGINAL_D2_FULL_RECEIPT",
        "status":"passed","identity":identity,"plan":binding(a.plan),"proof_authentication":checked,
        "environment_authentication":env_auth,"source_authentication":source_auth,
        "download_authentication":download_auth,"files":files,"source_commit":plan["source_commit"],
        "original_d2_donor_verified":True,"original_rows_1_4_verified":True,"full_Erdos128_proved":False,
        "H2_stock_verdict":None,"registered_stock_verdict":None,"large_imported_objects_copied":False})
    print(json.dumps({"status":"AUTHENTICATED_ORIGINAL_D2_RECEIPT_PACKAGED","new_objects":len(exports),
        "raw_receipt_files":len(files),"registered_stock_verdict":None}))

if __name__=="__main__":main()

