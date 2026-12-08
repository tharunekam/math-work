"""Check the exact affine odd/even chord and tied-hexagon declarations in stock Lean."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()


def git(folder,*command):
    return subprocess.check_output(["git","-C",folder,*command])


def save(path,data):
    path.write_bytes((json.dumps(data,indent=2)+"\n").encode())


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("project",type=Path)
    parser.add_argument("build",type=Path)
    parser.add_argument("receipts",type=Path)
    parser.add_argument("--sources-only",action="store_true")
    args=parser.parse_args()
    src=Path(__file__).resolve().parent
    out=args.receipts.resolve()
    build=args.build.resolve()
    project=args.project.resolve()
    out.mkdir(parents=True,exist_ok=True)
    build.mkdir(parents=True,exist_ok=True)
    lock=json.loads((src/"affine-sources.json").read_bytes())
    scan={}
    for module in lock["modules"]:
        name=module["name"]
        data=git(src,"show","HEAD:./"+name+".lean")
        assert blob(data)==module["source_blob"]
        assert (src/(name+".lean")).read_bytes().replace(b"\r\n",b"\n")==data
        text=data.decode()
        assert not re.search(r"\b(?:sorry|admit|unsafe|implemented_by|native_decide|axiom|sorryAx)\b",text)
        assert re.findall(r"^#print axioms (\S+)$",text,re.M)==module["declarations"]
        deps=[n for n in re.findall(r"^import (\S+)$",text,re.M) if not n.startswith("Mathlib.")]
        assert set(deps)<=scan.keys()
        (build/(name+".lean")).write_bytes(data)
        scan[name]={"git_blob":module["source_blob"],"source_sha256":sha(data),"imports":deps}
    assert len(scan)==5 and sum(len(row["declarations"]) for row in lock["modules"])==21
    commit=git(src,"rev-parse","HEAD").decode().strip()
    save(out/"source-audit.json",{"commit":commit,"modules":scan})
    if args.sources_only:
        print("Five authenticated modules with 21 requested declarations.",flush=True)
        return
    assert git(project,"rev-parse","HEAD").decode().strip()==lock["formal"]
    assert git(project/".lake/packages/mathlib","rev-parse","HEAD").decode().strip()==lock["mathlib"]
    lean=Path(shutil.which("lean")).resolve()
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[build,project/".lake/build/lib/lean",
                           *sorted((project/".lake/packages").glob("*/.lake/build/lib/lean"))])))
    version=subprocess.check_output([lean,"--version"],env=env,text=True).strip()
    assert lock["lean"] in version and "version 4.33.1" in version
    report={"commit":commit,"version":version,"formal":lock["formal"],"mathlib":lock["mathlib"],"modules":{}}
    rows=report["modules"]
    allowed={"propext","Classical.choice","Quot.sound"}
    for module in lock["modules"]:
        name=module["name"]
        row=rows[name]=dict(scan[name])
        blocked=[n for n in row["imports"] if not rows[n]["accepted"]]
        if blocked:
            row.update(accepted=False,blocked=blocked)
            save(out/"receipt.json",report)
            continue
        cmd=[str(lean),"-j1","-s","65536","-o",name+".olean",name+".lean"]
        start=time.monotonic()
        print("+",*cmd,flush=True)
        result=subprocess.run(cmd,cwd=build,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (out/(name+".log")).write_bytes(result.stdout)
        text=result.stdout.decode("utf-8",errors="replace")
        print(text,flush=True)
        printed=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",text,re.M)
        axioms={a for g in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",text) for a in re.findall(r"[\w.]+",g)}
        accepted=(result.returncode==0 and "warning:" not in text and "sorryAx" not in text
                  and printed==module["declarations"] and axioms<=allowed)
        row.update(accepted=bool(accepted),exit=result.returncode,command=cmd,cwd=str(build),
                   stdout_sha256=sha(result.stdout),declarations=printed,axioms=sorted(axioms),
                   seconds=round(time.monotonic()-start,3))
        if accepted:
            row["objects"]={}
            for suffix in (".olean",".olean.private",".olean.server",".ir",".ir.sig"):
                filename=name+suffix
                if (build/filename).is_file():
                    shutil.copyfile(build/filename,out/filename)
                    row["objects"][filename]=sha((out/filename).read_bytes())
        save(out/"receipt.json",report)
    report["exit"]=int(not all(row["accepted"] for row in rows.values()))
    save(out/"receipt.json",report)
    sys.exit(report["exit"])


if __name__=="__main__":
    main()
