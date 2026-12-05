"""Build the planar proofs and audit their axioms with the pinned Lean kernel."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import subprocess
import time

def digest(data):
    return sha256(data).hexdigest()

def write_json(path,data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=2)+"\n")
    tmp.replace(path)

def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("lean",type=Path)
    ap.add_argument("--cache",type=Path,help="resume a verified build in this directory")
    ap.add_argument("--six",action="store_true",help="include the six-view optimality certificate")
    args=ap.parse_args()
    root=Path(__file__).resolve().parent
    binary=args.lean.resolve()
    version=subprocess.check_output([str(binary),"--version"],text=True).strip()
    if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("wrong Lean compiler: "+version)
    compiler=digest(binary.read_bytes())
    folders=[root]
    entry=["Audit"]
    expected={"W386Planar."+s for s in ("planar_deletions_without_convex_six","planar_deletion_boundaries",
        "sixHasInterior","sixForcesOutcome","model_eq_orientation","area_ne_zero","x_strict")}
    if args.six:
        six=root.parent/"six-cover"
        subprocess.run([os.sys.executable,str(six/"generate.py")],check=True)
        folders.append(six)
        entry.append("OptimalityAudit")
        expected.update({"W386Planar.five_cannot_cover","W386SixCover.six_cover",
                         "W386SixCover.view_properties","W386SixCover.hasCover_iff"})
    files={f.stem:f for directory in folders for f in directory.glob("*.lean")}
    ordered=[]
    imports={}
    def dependencies(name):
        if name in ordered:
            return
        text=files[name].read_text()
        direct=re.findall(r"^import ([A-Za-z0-9_]+)$",text,re.MULTILINE)
        imports[name]=[s for s in direct if s!="Init"]
        for child in imports[name]:
            dependencies(child)
        ordered.append(name)
    for name in entry:
        dependencies(name)
    with TemporaryDirectory() as tmp:
        build=args.cache.resolve() if args.cache else Path(tmp)
        build.mkdir(parents=True,exist_ok=True)
        env=dict(os.environ,LEAN_PATH=str(build))
        cache=build/"progress.json"
        old=json.loads(cache.read_text()) if cache.exists() else {}
        accepted={}
        seen=set()
        for name in ordered:
            f=files[name]
            data=f.read_bytes()
            obj=build/(name+".olean")
            cmd=[str(binary),"-j1","-M750","-DwarningAsError=true"]
            if not name.startswith(("PlanarCoordinates","SixView")):
                cmd+=["-DmaxRecDepth=100000","-DmaxHeartbeats=1000000"]
            is_audit=name in entry
            if not is_audit:
                cmd+=["-o",obj.name]
            cmd.append(f.name)
            inputs={"compiler_sha256":compiler,"source_sha256":digest(data),"command":cmd,
                    "imports":{s:accepted[s]["object_sha256"] for s in imports[name]}}
            previous=old.get(name,{})
            if (not is_audit and previous.get("inputs")==inputs and obj.is_file()
                and previous.get("object_sha256")==digest(obj.read_bytes()) and previous.get("exit")==0):
                accepted[name]=previous
                continue
            (build/f.name).write_bytes(data)
            start=time.monotonic()
            run=subprocess.run(cmd,cwd=build,env=env,capture_output=True,text=True,timeout=360)
            log=run.stdout+run.stderr
            if run.returncode or "warning:" in log:
                raise RuntimeError(f"{name} exit {run.returncode}: {log[-4000:]}")
            row={"inputs":inputs,"exit":0,"seconds":round(time.monotonic()-start,3),"log":log}
            if is_audit:
                deps=re.findall(r"'([A-Za-z0-9_.]+)' depends on axioms: \[([^\]]*)\]",log)
                seen.update(re.findall(r"\x27([A-Za-z0-9_.]+)\x27 does not depend on any axioms",log))
                for n,words in deps:
                    if not set(words.split(", "))<={"propext","Classical.choice","Quot.sound"}:
                        raise ValueError(f"{n} uses unexpected axioms: {words}")
                    seen.add(n)
            else:
                row["object_sha256"]=digest(obj.read_bytes())
            accepted[name]=row
            old[name]=row
            write_json(cache,old)
            print(name,row["seconds"],flush=True)
        if expected!=seen:
            raise ValueError(f"axiom audit mismatch: {expected ^ seen}")
        report={"status":"accepted","compiler":version,"compiler_sha256":compiler,
                "coordinates_sha256":digest((root/"points.json").read_bytes()),"cases":48,"vertices":15,
                "modules":accepted,"fresh_imports":entry}
        if args.six:
            report["six_views_sha256"]=digest((root/"six-lists.json").read_bytes())
        write_json(root/("six-verified.json" if args.six else "verified.json"),report)
if __name__=="__main__":
    main()
