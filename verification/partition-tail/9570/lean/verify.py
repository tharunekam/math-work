"""Check the frozen bounded theorem against the registered Lean declarations."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path
from zipfile import ZipFile

root=Path(os.environ["GITHUB_WORKSPACE"])
results=root/"result"
project=root/"formal"
canonical=root/"canonical"
packet=root/"harness"/"verification"/"partition-tail"/"9570"/"lean"
results.mkdir(exist_ok=True)
expected={
    "statements/oeis-a239207.lean":("OMAStatements/S_oeis_a239207.lean","94d48d4646fe8451a587035531cf02a47df68fc1"),
    "reductions/oeis-a239207.R1.lean":("OMAReductions/R_oeis_a239207_R1.lean","c80fb6eaa0f10c01cae425e43314bccfeac3a14d"),
}
def sh(args,cwd):
    return subprocess.check_output(args,cwd=cwd,text=True,encoding="utf-8").strip()
def digest(data):
    return hashlib.sha256(data).hexdigest()
def gitblob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
def save(name,content):
    (results/name).write_text(json.dumps(content,indent=2)+"\n",encoding="utf-8")
def run(stem,args):
    print(stem,flush=True)
    start=time.monotonic()
    with (results/(stem+".log")).open("wb") as out:
        p=subprocess.run(args,stdout=out,stderr=subprocess.STDOUT,cwd=project)
    record={"command":args,"exit":p.returncode,"seconds":round(time.monotonic()-start,3)}
    save(stem+".json",record)
    if p.returncode:
        print((results/(stem+".log")).read_text(encoding="utf-8",errors="replace")[-4000:])
        raise SystemExit(p.returncode)

if __name__=="__main__":
    os.environ["PATH"]=os.environ["GRAPH_LEAN_BIN"]+os.pathsep+os.environ["PATH"]
    if sys.argv[1]=="prepare":
        assert sh(["git","rev-parse","HEAD"],project)=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
        assert sh(["git","rev-parse","HEAD"],project/".lake"/"packages"/"mathlib")=="0df444a360eaa60ab8c11dca51a86af692955474"
        assert sh(["git","rev-parse","HEAD"],canonical)=="05f9da0fc5dd66545667fa0dc84187ca9a998b27"
        bindings={}
        for src,(dest,blob) in expected.items():
            data=(canonical/src).read_bytes()
            assert gitblob(data)==blob
            assert sh(["git","rev-parse","HEAD:"+src],canonical)==blob
            target=project/dest
            target.parent.mkdir(exist_ok=True)
            target.write_bytes(data)
            bindings[dest]={"blob":blob,"sha256":digest(data)}
        save("registered-inputs.json",bindings)
        cfg=project/"lakefile.toml"
        for name in ("OMAStatements","OMAReductions"):
            txt=cfg.read_text(encoding="utf-8")
            assert f'name = "{name}"' not in txt
            with cfg.open("a",encoding="utf-8",newline="\n") as f:
                f.write(f'\n[[lean_lib]]\nname = "{name}"\nglobs = ["{name}.+"]\nleanOptions = {{ autoImplicit = true, relaxedAutoImplicit = true }}\n')
        with ZipFile(packet/"sources.zip") as z:
            manifest=json.loads(z.read("manifest.json"))
            assert set(z.namelist())=={"manifest.json"}|{m+".lean" for m in manifest["order"]}
            for m in manifest["order"]:
                assert re.fullmatch(r"[A-Za-z0-9_]+",m)
                data=z.read(m+".lean")
                assert digest(data)==manifest["sources"][m]["sha256"]
                (project/(m+".lean")).write_bytes(data)
            save("manifest.json",manifest)
        lean=sh(["lean","--version"],project)
        assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in lean
        save("versions.json",{"lean":lean,"zip_sha256":digest((packet/"sources.zip").read_bytes())})
        run("registered-environment",["lake","env",sys.executable,str(Path(__file__).resolve()),"compile"])
    else:
        assert sys.argv[1]=="compile"
        manifest=json.loads((results/"manifest.json").read_bytes())
        libs=project/".lake"/"build"/"lib"/"lean"
        libs.mkdir(parents=True,exist_ok=True)
        os.environ["LEAN_PATH"]=str(libs)+os.pathsep+os.environ.get("LEAN_PATH","")
        levels={}
        for m in manifest["order"]:
            source=(project/(m+".lean")).read_text(encoding="utf-8")
            deps=re.findall(r"^(?:public )?import\s+(\S+)",source,re.M)
            levels[m]=max([0]+[2 if x.startswith(("OMAStatements.","OMAReductions.")) else 1 if x.startswith("Mathlib.") else levels.get(x,0) for x in deps])
        pure=[m for m in manifest["order"] if levels[m]==0]
        mathlib=[m for m in manifest["order"] if levels[m]==1]
        registered=[m for m in manifest["order"] if levels[m]==2]
        for module in [*pure,*mathlib,None,*registered]:
            if module is None:
                run("registered-R1",["lake","build","OMAReductions.R_oeis_a239207_R1"])
                continue
            run(module+"-compile",["lean","-j1","-DElab.async=false","-DwarningAsError=true","-o",str(libs/(module+".olean")),module+".lean"])
            run(module+"-kernel",["leanchecker",module])
        audited={}
        for mod,decl in [("A239207TailBounded",manifest["bounded_theorem"]),("A239207TailRegistered",manifest["target"])]:
            log=(results/(mod+"-compile.log")).read_text(encoding="utf-8",errors="replace")
            m=re.search(re.escape(decl)+r"'? depends on axioms:\s*\[([^\]]*)\]",log)
            if m:
                axioms={s.strip() for s in m.group(1).split(",") if s.strip()}
            else:
                assert re.search(re.escape(decl)+r"'? does not depend on any axioms",log),log
                axioms=set()
            assert axioms<={"propext","Classical.choice","Quot.sound"}
            audited[decl]=sorted(axioms)
        save("bounded-theorem-accepted.json",{"verified":True,"axioms":audited,"theorems":list(audited),"modules":len(manifest["order"])})
