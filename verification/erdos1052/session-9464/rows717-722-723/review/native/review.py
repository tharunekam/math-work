#!/usr/bin/env python3
"""Inert syntax, byte-binding, schema and literal-contract checks; no Lean/generation."""
import ast
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import sys

base=Path(__file__).resolve().parent
payload=json.loads((base/"full_input.json").read_bytes())
stage=base/"staged"
stage.mkdir(exist_ok=True)
checks=[]
def check(name,condition):
    checks.append({"name":name,"pass":bool(condition)})
    if not condition:
        raise RuntimeError(name)
def binding(data):
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
manifest=payload["manifest"]
entries={x["path"]:x for x in manifest["files"]}
check("exact18file_inventory",len(entries)==len(payload["files"])==18)
trees={}
for item in payload["files"]:
    path=stage/item["path"]
    check("safe:"+item["path"],path.resolve().is_relative_to(stage.resolve()))
    raw=item["content"].encode("utf-8")
    actual=binding(raw)
    check("binding:"+item["path"],all(actual[k]==entries[item["path"]][k] for k in actual))
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(raw)
    if path.suffix==".py":
        trees[item["path"]]=ast.parse(raw,filename=str(path))
        compile(raw,str(path),"exec")
        check("python_syntax:"+item["path"],True)
(stage/"bundle-manifest.json").write_text(payload["manifest_content"],encoding="utf-8")
check("manifest_hash",binding((stage/"bundle-manifest.json").read_bytes())["sha256"]==payload["manifest_sha256"])
pipeline={}
pipeline["__name__"]="inert_pipeline_review"
pipeline["__file__"]=str(stage/"harness/pipeline.py")
exec(compile((stage/"harness/pipeline.py").read_bytes(),pipeline["__file__"],"exec"),pipeline)
got,raw=pipeline["authenticate"](stage.resolve(),payload["manifest_sha256"])
check("actual_pipeline_authenticate",got==manifest and raw==(stage/"bundle-manifest.json").read_bytes())
oldtree=ast.parse(payload["original_emitter"])
def functions(tree):
    return {n.name:ast.dump(n,include_attributes=False) for n in tree.body if isinstance(n,ast.FunctionDef)}
oldf=functions(oldtree)
def signature(text,name):
    found=re.search(r"\btheorem\s+"+re.escape(name)+r"\s*:\s*([\s\S]*?)\s*:=",text)
    if not found:
        raise RuntimeError("missing theorem "+name)
    text=found.group(1).replace("WitegForest.Mode.ordinary",".ordinary").replace("WitegForest.Mode.sixHoles",".sixHoles")
    for qualifier in ("WitegRejectedCover.","WitegNumericInstructions.","WitegForest."):
        text=text.replace(qualifier,"")
    return re.sub(r"\s+","",text)
expansions=[]
for row in payload["rows"]:
    number=row["packet"]
    name=f"generation/emit_row{number}.py"
    newf=functions(trees[name])
    for helper in ("natural","state","cursor","expand"):
        check(f"unchanged_{helper}_{number}",newf[helper]==oldf[helper])
    module={"__name__":f"inert_emitter_{number}","__file__":str(stage/name)}
    exec(compile((stage/name).read_bytes(),str(stage/name),"exec"),module)
    check(f"packed_{number}",module["PACKED"]==row["packed"])
    code,digits=module["expand"](int(row["packed"],16)>>7)
    check(f"actions_{number}",len(digits)==row["actions"])
    check(f"digit_counts_{number}",{str(k):digits.count(k) for k in (0,1,8)}==row["action_counts"])
    digest=hashlib.sha256(str(code).encode()).hexdigest()
    check(f"expanded_code_{number}",digest==row["expanded_code_decimal_sha256"])
    check(f"cutoff_{number}",str(2**(int(row["packed"],16)%128))==row["cutoff"])
    original=(stage/"inputs"/Path(row["original_path"]).name).read_text()
    guard=(stage/f"review/Row{number}Contract.lean").read_text()
    for theorem in ("position","accepted","closed"):
        check(f"exact_guard_{number}_{theorem}",signature(original,theorem)==signature(guard,theorem+"_exact"))
        check(f"guard_reference_{number}_{theorem}",f"E1052Session9464.Row{number}.{theorem}" in guard)
    check(f"guard_import_{number}",f"import lemmas.E1052Session9464.Row{number}.Final" in guard)
    expansions.append({"row":number,"actions":len(digits),"expanded_code_sha256":digest})
yaml_status="not_available"
try:
    import yaml
except ImportError:
    pass
else:
    workflow=yaml.load((base/"prepared-workflow.yml").read_text(),Loader=yaml.BaseLoader)
    check("workflow_rows",workflow["jobs"]["prove"]["strategy"]["matrix"]["row"]==["717","722","723"])
    check("workflow_permissions",workflow["permissions"]=={"contents":"read"})
    check("workflow_trigger_only_request",workflow["on"]["push"]["paths"]==["verification/erdos1052/session-9464/rows717-722-723/hosted/request.json"])
    check("workflow_manifest_pin",workflow["jobs"]["prove"]["env"]["BUNDLE_MANIFEST_SHA256"]==payload["manifest_sha256"])
    check("workflow_runner_timeout",workflow["jobs"]["prove"]["timeout-minutes"]=="45")
    for step in workflow["jobs"]["prove"]["steps"]:
        script=step.get("run","")
        if "python3 -I - <<" in script:
            inline=script.split("python3 -I - <<'PY'\n",1)[1].rsplit("\nPY",1)[0]
            compile(inline,"workflow-inline-authentication","exec")
            check("workflow_inline_python_syntax",True)
    yaml_status="parsed_and_schema_checked"
receipt={"schema_version":1,"status":"PASS_INERT_NATIVE_PYTHON_REVIEW",
         "session_id":payload["session_id"],"claim_commit":payload["claim_commit"],
         "finished_utc":datetime.now(timezone.utc).isoformat(),"python_executable":sys.executable,
         "python_version":sys.version,"command":"python3 /workspace/scratch/7fa07c0fe7ca/rows717_722_723_local_check/review.py",
         "manifest_sha256":payload["manifest_sha256"],"checks_passed":len(checks),"checks":checks,
         "expansions":expansions,"yaml":yaml_status,"lean_executed":False,
         "generator_or_emitter_main_executed":False,"proof_verdict":None}
(base/"review-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps({k:v for k,v in receipt.items() if k not in ("checks","python_version")},indent=2))
