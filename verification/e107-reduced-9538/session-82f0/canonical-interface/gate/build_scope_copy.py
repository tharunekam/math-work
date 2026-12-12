#!/usr/bin/env python3
"""Rebuild the isolated, inactive E107 prototype gate; no Git or Lean execution."""
from pathlib import Path
import ast
import copy
import difflib
import hashlib
import json

GATE = Path(__file__).resolve().parent
REPO = GATE.parents[4]
SESSION = "sess-20261211-2255-82f0"
CLAIM = "f5c687fe1a81643dd9bc89615f54710ca72df406"
OLD_SESSION = "sess-20261211-2304-n2xr"
WORKER = "3600b977b8e9ca8656fd1f7fe5aff5dff3ced5b1"
LIVE_WORKFLOW = ".github/workflows/e107-canonical-82f0.yml"
PINS = {
 "check.py": "883173983df1491ab361b856927306990c03417d5b51260fb5d2ecf41ac010ee",
 "request.json": "581eb089ed553346914a306dd22a4d884a5d3114919d94ab23bb5fcc1084311f",
 "e107-canonical-n2xr.yml": "35490fd5fdeabda4ee9acf9311a039015c7be3a2811b69b395b6f5ea137d0ac0",
}
EXPECTED_SOURCES = {
 "root": "e75848b7f627a9191da6bddb32df06ed577527ff3f27bee609d4b94183befb08",
 "child": "df8839cc261fc8ced681454aa0091cf6ce95072310b1f382e1fc6ccf32baeec3",
 "leaf": "fabd7826e33a8a8d9fc660404917013672e6319e9ad384c729b7b304ed0ab9f0",
}

def fp(b):
    return {"bytes": len(b), "git_blob": hashlib.sha1(
        b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest(),
        "sha256": hashlib.sha256(b).hexdigest()}

def rel(p):
    return p.relative_to(REPO).as_posix()

def encoded(d):
    return (json.dumps(d, indent=2, ensure_ascii=False) + "\n").encode()

def put(name, b):
    (GATE / name).write_bytes(b)

def changes(a,b,path=""):
    if isinstance(a,dict) and isinstance(b,dict):
        out=[]
        for key in a:
            if key not in b: out.append({"path":path+"/"+key,"removed":a[key]})
            else: out.extend(changes(a[key],b[key],path+"/"+key))
        for key in b:
            if key not in a: out.append({"path":path+"/"+key,"added":b[key]})
        return out
    if isinstance(a,list) and isinstance(b,list) and len(a)==len(b):
        return [row for i,(x,y) in enumerate(zip(a,b)) for row in changes(x,y,path+"/"+str(i))]
    return [] if a==b else [{"path":path,"old":a,"new":b}]

def main():
    baseline={name:(GATE/"baseline"/name).read_bytes() for name in PINS}
    for name,b in baseline.items(): assert fp(b)["sha256"]==PINS[name]
    old_request=json.loads(baseline["request.json"])
    assert encoded(old_request)==baseline["request.json"]
    driver=baseline["check.py"]
    before=b'need(request["session"] == "'+OLD_SESSION.encode()+b'", "Wrong owning session")'
    after=b'need(request["session"] == "'+SESSION.encode()+b'", "Wrong owning session")'
    assert driver.count(before)==1
    driver=driver.replace(before,after)
    assert driver.replace(after,before)==baseline["check.py"]
    ast.parse(driver.decode())
    workflow=baseline["e107-canonical-n2xr.yml"]
    substitutions=[
      (b"E107 genuine canonical interface and real child n2xr",
       b"E107 genuine canonical interface and real child 82f0"),
      (b"session-n2xr",b"session-82f0"),
      (b"E107CanonicalN2xr",b"E107Session82f0/Prototype"),
      (b"e107-canonical-n2xr",b"e107-canonical-82f0"),
    ]
    workflow_changes=[]
    for old,new in substitutions:
        n=workflow.count(old);assert n>0
        workflow_changes.append({"old":old.decode(),"new":new.decode(),"occurrences":n})
        workflow=workflow.replace(old,new)
    inverse=workflow
    for old,new in reversed(substitutions): inverse=inverse.replace(new,old)
    assert inverse==baseline["e107-canonical-n2xr.yml"]
    assert b"n2xr" not in workflow
    if (REPO/LIVE_WORKFLOW).exists():
        assert (REPO/LIVE_WORKFLOW).read_bytes()==workflow
    request=copy.deepcopy(old_request)
    request["session"]=SESSION
    request["claim_commit"]=CLAIM
    request["workflow_path"]=LIVE_WORKFLOW
    source_records=[]
    for i,row in enumerate(request["stages"]):
        old=old_request["stages"][i]
        path="lemmas/E107Session82f0/Prototype/"+row["id"].capitalize()+".lean"
        b=(REPO/path).read_bytes()
        actual=fp(b);assert actual["sha256"]==EXPECTED_SOURCES[row["id"]]
        assert b.count(b"/-!")==1
        restored=b.replace(b"/-!",b"/-",1)
        assert fp(restored)=={k:old[k]for k in ("bytes","git_blob","sha256")}
        assert len(b)==len(restored)+1
        row["source_path"]=path
        row.update(actual)
        source_records.append({"id":row["id"],"source_path":path,"new":actual,
            "original_source_path":old["source_path"],"original":fp(restored),
            "inserted_byte":"!","inserted_byte_offset":b.index(b"/-!")+2,
            "inverse_recovers_original":True,"proof_types_data_and_credit_text_unchanged":True})
    request["provenance"]["module_documentation_repair"]={
        "session":SESSION,"claim_commit":CLAIM,"original_v2_worker":WORKER,
        "original_v2_run":48930296156,"original_artifact_id":16598232335,
        "original_artifact_sha256":"8bb98bb26c1172ad67b59850e8cb1e24e29f6162aaf1e1713f6074382406b545",
        "repair":"Only insert ! in each existing leading credit block to make a module docstring; all other candidate bytes remain exact.",
        "full_990_scope_claimed":False,"publication_scope_claimed":False,
        "original_driver_sha256":PINS["check.py"],
        "original_request_sha256":PINS["request.json"],
        "original_workflow_sha256":PINS["e107-canonical-n2xr.yml"],
    }
    allowed={"/session","/claim_commit","/workflow_path","/provenance/module_documentation_repair"}
    allowed|={f"/stages/{i}/{key}"for i in range(3)
              for key in ("source_path","bytes","git_blob","sha256")}
    request_changes=changes(old_request,request)
    assert {r["path"]for r in request_changes}==allowed
    invariant_keys=["schema","enabled","scope","upstream","runtime","canonical","execution","audit"]
    assert all(request[k]==old_request[k]for k in invariant_keys)
    for i,row in enumerate(request["stages"]):
        assert {k:v for k,v in row.items()if k not in ("source_path","bytes","git_blob","sha256")}=={
            k:v for k,v in old_request["stages"][i].items()
            if k not in ("source_path","bytes","git_blob","sha256")}
    assert len(request["upstream"]["trusted_files"])==98
    assert len(request["canonical"])==6
    assert len(request["audit"]["axiom_names"])==7
    assert len(request["audit"]["examples"])==3
    request_bytes=encoded(request)
    put("check.py",driver);put("request.json",request_bytes)
    put("e107-canonical-82f0.yml",workflow)
    repair_manifest=REPO/"verification/e107-reduced-9538/session-82f0/canonical-interface/source-repair/repair.json"
    assert fp(repair_manifest.read_bytes())["sha256"]=="5cb4085bd29989629b79359ffe68d965bf7e81c4ce1b8aca9c5a8625d8d36205"
    report={
      "session":SESSION,"claim_commit":CLAIM,"status":"INACTIVE_SCOPE_ONLY_GATE_DRAFT",
      "source_repair_manifest":{"path":rel(repair_manifest),**fp(repair_manifest.read_bytes())},
      "baseline_worker":WORKER,"baseline_run":48930296156,
      "baseline_files":[{"path":rel(GATE/"baseline"/n),**fp(b)}for n,b in baseline.items()],
      "driver":{"path":rel(GATE/"check.py"),**fp(driver),"substitutions":[{
         "old":before.decode(),"new":after.decode(),"occurrences":1}],
         "inverse_exact":True,"python_ast_parse_passed":True,"executable_logic_unchanged":True},
      "workflow":{"draft_path":rel(GATE/"e107-canonical-82f0.yml"),
          "intended_live_path":LIVE_WORKFLOW,**fp(workflow),
          "substitutions":workflow_changes,"inverse_exact":True,
          "live_path_written_by_this_builder":False},
      "request":{"path":rel(GATE/"request.json"),**fp(request_bytes),
          "changed_json_paths":request_changes,"unchanged_top_level_blocks":invariant_keys,
          "stage_contracts_unchanged":True,"prior_provenance_preserved":True},
      "sources":source_records,
      "preserved_gates":{"stock_stages":3,"strict_compiler_fresh_kernel_pairs":4,
          "ordered_named_axiom_reports":7,"public_exact_type_examples":3,
          "genuine_canonical_ancestor_source_object_invariants":6,
          "trusted_upstream_files":98,"full_tools_tree":"83f9c965455be41ed173b8ee5ab2ce9eae341a31",
          "execution_policy":request["execution"],"all_runtime_and_checker_pins_unchanged":True},
      "acceptance":{"new_lean_execution":False,"new_workflow_run":None,
          "new_stock_verdict":None,"new_strict_native_verdict":None,
          "all_990_canonical_leaves_proved":False,"root_problem_proved":False,
          "publication_performed":False},
    }
    put("scope-adaptation.json",encoded(report))
    sections=[]
    for oldname,newname,b in [("check.py","check.py",driver),
        ("request.json","request.json",request_bytes),
        ("e107-canonical-n2xr.yml","e107-canonical-82f0.yml",workflow)]:
        sections.extend(difflib.unified_diff(baseline[oldname].decode().splitlines(True),
            b.decode().splitlines(True),fromfile="baseline/"+oldname,tofile=newname))
    put("scope-adaptation.diff","".join(sections).encode())
    names=["baseline/check.py","baseline/request.json","baseline/e107-canonical-n2xr.yml",
           "check.py","request.json","e107-canonical-82f0.yml","scope-adaptation.json",
           "scope-adaptation.diff","build_scope_copy.py","README.md"]
    manifest={"session":SESSION,"claim_commit":CLAIM,"status":"INACTIVE_UNCOMPILED_REVIEW_PACKET",
        "files":[{"path":rel(GATE/n),**fp((GATE/n).read_bytes())}for n in names],
        "bound_sources":source_records,"live_workflow_not_part_of_this_packet":True,
        "activation_owner":"/root/lean_runtime"}
    put("staging-manifest.json",encoded(manifest))
    print(json.dumps({"driver":fp(driver),"request":fp(request_bytes),"workflow":fp(workflow),
         "adaptation":fp((GATE/"scope-adaptation.json").read_bytes()),
         "staging_manifest":fp((GATE/"staging-manifest.json").read_bytes()),
         "files":len(names),"new_Lean_runs":0},indent=2))

if __name__=="__main__":main()

