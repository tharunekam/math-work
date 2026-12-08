"""Strict modular graph verification on the pinned stock Linux kernel."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import time

worker = Path(__file__).resolve().parents[1]
project = Path("formal").resolve()
out = Path("results").resolve()
modules = out/"modules"
modules.mkdir(exist_ok=True, parents=True)
specs = json.loads((worker/"geometry-kernel/modules.json").read_bytes())
pins = json.loads((worker/"checker/inputs.json").read_bytes())
lean = Path(os.environ["GRAPH_LEAN"])/"bin/lean"
lake = lean.with_name("lake")
version = subprocess.check_output([lean,"--version"],text=True).strip()
def head(path):
    return subprocess.check_output(["git","-C",path,"rev-parse","HEAD"],text=True).strip()
if pins["kernel"] not in version or head(project)!=pins["formal"] or head(project/".lake/packages/mathlib")!=pins["mathlib"]:
    raise ValueError("unexpected Lean, Mathlib or formal-conjectures revision")
raw = subprocess.check_output([lake,"env","printenv","LEAN_PATH"],cwd=project,text=True).strip()
paths = [str((project/p).resolve()) for p in raw.split(os.pathsep) if p]
def digest(data):
    return sha256(data).hexdigest()
def save(name,record):
    (out/(name+".json")).write_text(json.dumps(record,indent=2)+"\n",encoding="utf8")
    print(json.dumps(record),flush=True)
def run(label,args,limit):
    start=time.monotonic()
    try:
        p=subprocess.run(args,cwd=modules,env=env,capture_output=True,timeout=limit)
        code,stdout,stderr=p.returncode,p.stdout,p.stderr
    except subprocess.TimeoutExpired as ex:
        code,stdout,stderr=124,ex.stdout or b"",ex.stderr or b""
    (out/(label+".stdout")).write_bytes(stdout)
    (out/(label+".stderr")).write_bytes(stderr)
    return {"command":list(map(str,args)),"cwd":str(modules),"exit":code,"seconds":round(time.monotonic()-start,3),
            "stdout":stdout.decode(errors="replace"),"stderr":stderr.decode(errors="replace")}
passed={}
for name,spec in specs.items():
    modules = out/("standalone" if spec.get("standalone") else "modules")
    modules.mkdir(exist_ok=True)
    env = dict(os.environ,LEAN_PATH=os.pathsep.join([str(modules)]+paths))
    if any(not passed.get(dep) for dep in spec["needs"]):
        passed[name]=False
        save(name,{"module":name,"skipped":"dependency did not compile"})
        continue
    src=(worker/spec["path"]).read_bytes()
    if "input" in spec:
        if digest(src)!=spec["input"]:
            raise ValueError("incorrect complete input: "+name)
        src,found,_=src.partition(b"namespace W402.LongestPath.Fixed.P03\n")
        if not found:
            raise ValueError("missing packet boundary")
        if spec["kind"]=="canonical-prefix":
            first,src=src.split(b"\n",1)
            if first!=b"import "+pins["target_module"].encode():
                raise ValueError("unexpected prerequisite")
    if digest(src)!=spec["sha"]:
        raise ValueError("incorrect module: "+name)
    (modules/(name+".lean")).write_bytes(src)
    rec={"module":name,"commit":os.environ["GITHUB_SHA"],"lean":version,"mathlib":pins["mathlib"],
         "formal":pins["formal"],"source_sha256":digest(src)}
    check=run(name,[lean,"-j1","-DwarningAsError=true","-o",name+".olean",name+".lean"],spec.get("seconds",1000 if name=="CapacityExamples" else 600))
    rec["compile"]=check
    ok=check["exit"]==0 and not check["stdout"] and not check["stderr"]
    if ok:
        rec["object_sha256"]=digest((modules/(name+".olean")).read_bytes())
        (modules/"ExportAudit.lean").write_text("import "+name+"\n"+"".join("#print axioms "+d+"\n" for d in spec["decls"]),encoding="utf8")
        audit=run(name+"-audit",[lean,"-j1","-DwarningAsError=true","ExportAudit.lean"],180)
        rec["audit"]=audit
        axioms={}
        for decl in spec["decls"]:
            match=re.search(re.escape("'"+decl+"' depends on axioms:")+r"\s*\[([^\]]*)\]",audit["stdout"],re.S)
            empty=("'"+decl+"' does not depend on any axioms") in audit["stdout"]
            axioms[decl]=[x.strip() for x in match[1].split(",") if x.strip()] if match else ([] if empty else ["unreported"])
        ok=audit["exit"]==0 and not audit["stderr"] and all(set(x)<={"propext","Classical.choice","Quot.sound"} for x in axioms.values())
        rec["axioms"]=axioms
    passed[name]=ok
    rec["passed"]=ok
    save(name,rec)
raise SystemExit(0 if all(passed.values()) else 1)
