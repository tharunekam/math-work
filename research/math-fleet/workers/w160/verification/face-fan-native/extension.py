"""Compile the independent 15-cell symmetry extension against available router objects."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

base = Path.cwd()
formal = base / "formal"
result = base / "result"
result.mkdir(exist_ok=True)
sources = result / "symmetry-sources"
sources.mkdir(exist_ok=True)
params = json.loads(Path(__file__).with_name("symmetry.json").read_text())
primary = json.loads((result / "router-checks.json").read_bytes())["checks"]
env = os.environ.copy()
env.update(json.loads((base / "support/runtime.json").read_bytes())["vars"])
state = {"sources": {}, "checks": {}, "axioms": {}}
sha = lambda s: hashlib.sha256(s).hexdigest()


def write():
    (result / "symmetry-checks.json").write_text(json.dumps(state,indent=2)+"\n")


def run(module, emit):
    path = formal / (module + ".lean")
    obj = formal / (module + ".olean")
    cmd = ["lean","-j1","-M5000"]
    if emit:
        obj.unlink(missing_ok=True)
        cmd += ["-o",obj.name]
    cmd += [path.name]
    try:
        p = subprocess.run(cmd,cwd=formal,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=1800)
        status,out = p.returncode,p.stdout
    except subprocess.TimeoutExpired as error:
        status,out = 124,(error.stdout or b"") + b"\nper-module timeout\n"
    log = out.decode(errors="replace")
    (result / (module+".log")).write_bytes(out)
    ok = status == 0 and all(x not in log for x in ["sorryAx","declaration uses 'sorry'","error:"])
    if emit:
        ok = ok and obj.is_file() and obj.stat().st_size>0
    state["checks"][module] = {"passed": ok, "command": cmd, "exit": status,
        "sourceSHA256": sha(path.read_bytes()),"stdoutSHA256":sha(out)}
    if ok and emit:
        state["checks"][module]["objectSHA256"]=sha(obj.read_bytes())
    print(module, "PASS" if ok else "FAIL", log[:12000], flush=True)
    write()
    return ok,log


def main():
    for folder in ("symmetry","historic"):
        head=subprocess.check_output(["git","-C",folder,"rev-parse","HEAD"],text=True).strip()
        assert head == params[folder], (folder,head)
    for module, item in params["inputs"].items():
        content=subprocess.check_output(["git","-C",item["checkout"],"cat-file","blob","HEAD:"+item["path"]])
        oid=hashlib.sha1(b"blob "+str(len(content)).encode()+b"\0"+content).hexdigest()
        assert (len(content),sha(content),oid)==(item["bytes"],item["sha256"],item["git"]),module
        (sources/(module+".lean")).write_bytes(content)
        (formal/(module+".lean")).write_bytes(content)
        state["sources"][module]=item
    write()
    for module in ("TenSymmetry","TenSigned","MeshFifteen","CoversUnion","FifteenAssembly"):
        src=(formal/(module+".lean")).read_text()
        deps=[d for ln in src.splitlines() if ln.startswith("import ") for d in ln.split()[1:]
              if not d.startswith("Mathlib")]
        blocked=[d for d in deps if not (state["checks"].get(d, primary.get(d,{}))).get("passed")]
        if blocked:
            state["checks"][module]={"passed":False,"blocked_by":blocked}
            print(module,"BLOCKED",blocked,flush=True);write();continue
        ok,_=run(module,True)
        if ok and module in params["targets"]:
            fresh="Fresh"+module
            names=params["targets"][module]
            content="import "+module+"\n"+"".join("#check "+t+"\n#print axioms "+t+"\n" for t in names)
            (formal/(fresh+".lean")).write_text(content)
            (sources/(fresh+".lean")).write_text(content)
            ok,log=run(fresh,False)
            if not ok:
                continue
            for t in names:
                m=re.search("'"+re.escape(t)+r"' depends on axioms:\s*\[([^\]]*)\]",log)
                if m:
                    axioms=[s.strip() for s in m.group(1).split(",") if s.strip()]
                else:
                    assert "'"+t+"' does not depend on any axioms" in log,t
                    axioms=[]
                assert set(axioms)<={"propext","Classical.choice","Quot.sound"}
                state["axioms"][t]=axioms
            write()
    state["passed"]=all(v["passed"] for v in state["checks"].values()) and all(
        t in state["axioms"] for ts in params["targets"].values() for t in ts)
    write()
    if not state["passed"]:
        raise SystemExit(1)

if __name__=="__main__":
    main()
