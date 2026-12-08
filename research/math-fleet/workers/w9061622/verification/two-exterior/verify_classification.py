"""Build the exact graph classification from a checked-out worker directory using Lean 4.33.1."""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
TOPS = ("RawTwoExteriorModels", "RegularTwoExteriorExclusion", "TargetIntervalLeave")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FOLDERS = ("local-quotient", "quotient-spectrum", "exterior-graph")

def ordered_sources(worker):
    available = {p.stem: p for directory in FOLDERS for p in (worker / directory).glob("*.lean")}
    ordered = {}
    def visit(module):
        if module in ordered or module == "Init":
            return
        source = available[module]
        imports = re.findall(r"^(?:(?:public|private|meta) )*import (?:all )?([\w.]+)\s*$", source.read_text(), re.M)
        if not imports:
            raise ValueError(f"{module} has no explicit imports")
        for prerequisite in imports:
            visit(prerequisite)
        ordered[module] = source
    for top in TOPS:
        visit(top)
    return ordered

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--core-setup", type=Path, help="Core-only artifact map for a split Lean distribution on Linux")
    parser.add_argument("--source-commit", required=True)
    args=parser.parse_args()
    version=subprocess.check_output([args.lean,"--version"],text=True).strip()
    if PIN not in version: raise ValueError(version)
    worker=args.worker.resolve()
    manifest=ordered_sources(worker)
    base=json.loads(args.core_setup.read_text()) if args.core_setup else None
    fds=[]
    if base:
        for name in base["importArts"]:
            if name.split(".")[0] not in {"Init","Lean","Lake","LakeMain","LeanChecker","LeanIR","Leanc","Std"}:
                raise ValueError("Core map contains a project module: "+name)
    data={"lean_version":version,"source_commit":args.source_commit,"top_modules":TOPS,
          "independent_build":True,"external_lean_dependencies":["Init"],"modules":[]}
    with TemporaryDirectory(prefix="clean-graph-",dir=args.receipt.parent) as b:
        build=Path(b).resolve()
        for name,src in manifest.items():
            artifact=build/(name+".olean")
            cmd=[args.lean,"-j1"]
            if base:
                base["name"]=name
                setup=build/"module.setup.json"
                setup.write_text(json.dumps(base))
                cmd+=["--setup="+str(setup)]
            cmd+=["-o",str(artifact),str(src)]
            p=subprocess.run(cmd,capture_output=True,text=True,pass_fds=fds,env=dict(os.environ,LEAN_PATH=str(build)))
            out=p.stdout+p.stderr
            axs={a.strip() for block in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",out) for a in block.split(",") if a.strip()}
            if p.returncode or re.search(r"\bsorryAx\b|: warning:|: error:|declaration uses 'sorry'",out) or not axs<=ALLOWED:
                raise RuntimeError(name+" failed\n"+out)
            if name in TOPS and "depends on axioms:" not in out:
                raise RuntimeError(name+" has no axiom report")
            data["modules"].append(dict(name=name,path=src.relative_to(worker).as_posix(),
                source_sha256=sha256(src.read_bytes()).hexdigest(),compiled_sha256=sha256(artifact.read_bytes()).hexdigest(),
                command=cmd,exit=p.returncode,stdout=p.stdout,stderr=p.stderr))
            if base:
                def stash(suffixes):
                    parts=[]
                    for suffix in suffixes:
                        f=build/(name+suffix)
                        if f.exists():
                            fd=os.memfd_create("fresh-lean-build")
                            with os.fdopen(os.dup(fd),"wb") as o: o.write(f.read_bytes())
                            os.lseek(fd,0,os.SEEK_SET)
                            fds.append(fd)
                            parts.append(f"/proc/self/fd/{fd}")
                            f.unlink()
                    return parts
                base["importArts"][name]=[stash((".olean",".olean.server",".olean.private")),stash((".ir.sig",".ir"))]
            if len(data["modules"])%10==0:print("Compiled",len(data["modules"]),"/",len(manifest),flush=True)
    data["checked_utc"]=datetime.now(timezone.utc).isoformat()
    data["exit_status"]=0
    args.receipt.write_text(json.dumps(data,indent=2)+"\n")
    print("Verified",len(manifest),"modules including",", ".join(TOPS),flush=True)

if __name__=="__main__":
    main()
