"""Consume an already verified 53-module local replay; check a further exact original-reader module."""
import argparse, hashlib, json, os, re, runpy, shutil, subprocess, sys
from pathlib import Path

def sha(b): return hashlib.sha256(b).hexdigest()
def require(ok,msg):
    if not ok: raise RuntimeError(msg)
def check():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--runtime",type=Path,required=True)
    ap.add_argument("--root",type=Path,required=True)
    ap.add_argument("--source",type=Path,required=True)
    ap.add_argument("--source-sha",required=True)
    ap.add_argument("--names",nargs="+",required=True)
    ap.add_argument("--limit",type=int,default=1400)
    a=ap.parse_args()
    root=a.root.resolve()
    module=a.source.stem
    require(re.fullmatch("[A-Za-z][A-Za-z0-9_]*",module),"Module name differs")
    runtime=a.runtime.resolve()
    base=json.loads((root/"receipt.json").read_text())
    require(base["status"]=="source_bound_original_dispatch_zero_verified" and
            len(base["modules"])==53 and all(m["accepted"] for m in base["modules"]),"Incomplete assembly replay")
    helper_path=root/"helper.py"
    require(sha(helper_path.read_bytes())=="1b3a684941eaddab5ac14d4fa5f3a66620b3985b383adf00ec3f6a7b47f485b4","Runner mismatch")
    helper=runpy.run_path(str(helper_path),run_name="reader_verified_logging")
    source=root/a.source.name
    require(not source.exists() and not (root/(module+".olean")).exists(),"Use a fresh module")
    shutil.copyfile(a.source,source)
    def identity():
        for m in base["modules"]:
            for ext,tag in [(".lean","source"),(".olean","object")]:
                require(sha((root/(m["module"]+ext)).read_bytes())==m[tag]["sha256"],"Dependency changed: "+m["module"])
        require(sha(source.read_bytes())==a.source_sha,"Source SHA differs")
        for n,h in helper["BINARY_HASHES"].items():
            require(sha((runtime/"bin"/n).read_bytes())==h,"Binary SHA differs")
    identity()
    env=dict(os.environ,LEAN_PATH=str(root),LEAN_SYSROOT=str(runtime),LEAN_NUM_THREADS="1",
             LD_LIBRARY_PATH=str(runtime/"lib/lean")+":"+str(runtime/"lib"))
    release=subprocess.check_output([str(runtime/"bin/lean"),"--version"],env=env,text=True).strip()
    require(release==base["runtime"],"Lean version differs")
    result={"module":module,"assembly_receipt_sha256":sha((root/"receipt.json").read_bytes()),"source_sha256":a.source_sha,
            "source_bytes":source.stat().st_size,"runtime":release,"binary_sha256":helper["BINARY_HASHES"],
            "canonical_acceptance":False,"accepted":False,"commands":[]}
    def save(): helper["record"](root/(module+".json"),result)
    save()
    for label,argv in [("compile",[str(runtime/"bin/lean"),"-j1","-s65536","-M"+str(a.limit),"-DElab.async=false","-DautoImplicit=false","-DwarningAsError=true","-o",module+".olean",source.name]),("kernel",[str(runtime/"bin/leanchecker"),"-v",module])]:
        cmd=helper["command"](argv,root,env,root/"logs"/module,label,300)
        cmd["raw_output"]=Path(cmd["log"]).read_text(errors="replace")
        result["commands"].append(cmd)
        save()
        print(label,cmd["exit_code"],cmd["wall_seconds"],cmd["peak_rss_kib"],flush=True)
        if not helper["succeeded"](cmd):
            print(cmd["raw_output"][-3800:])
            raise RuntimeError("Failed "+label)
        if label=="compile":
            result["axioms"]={name:helper["axioms"](Path(cmd["log"]),name) for name in a.names}
            result["objects"]=helper["artifacts"](root,module)
            require(module+".olean" in result["objects"],"Compiler object missing")
        identity()
        require(helper["artifacts"](root,module)==result["objects"],"Object changed")
    result["accepted"]=True
    save()
    print("Verified",module,"in the Init-only projection; no canonical acceptance.",flush=True)
if __name__=="__main__":check()
