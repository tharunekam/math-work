"""Compile the original measured chart and the sparse real obstruction in dependency order."""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import time

FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
LOADER_PATH = "research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"
STANDARD = {"propext","Quot.sound","Classical.choice"}


def sha(data): return hashlib.sha256(data).hexdigest()
def blob(data): return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
def head(path): return subprocess.check_output(["git","-C",path,"rev-parse","HEAD"],text=True).strip()


def main():
    workspace=Path.cwd()
    lockfile=Path(__file__).resolve().parent/"chart-sources.json"
    lock=json.loads(lockfile.read_bytes())
    assert len(lock["modules"])==len({v["name"] for v in lock["modules"]})==102
    assert set(lock["targets"])=={"CappedSparseReal","CappedPhysicalChordMask"}
    seen=set()
    for entry in lock["modules"]:
        assert set(entry["imports"])<=seen,entry
        seen.add(entry["name"])
    assert set(lock["targets"])<=seen
    for name,rec in lock["providers"].items():
        assert head(workspace/name)==rec["commit"]
    formal=workspace/"formal"
    assert head(formal)==FORMAL and head(workspace/"harness")==os.environ["GITHUB_SHA"]
    loader=workspace/"native-loader"/LOADER_PATH
    assert head(workspace/"native-loader")=="4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf"
    assert blob(loader.read_bytes())=="8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
    out=workspace/"receipts"
    hashes=out/"objects"
    out.mkdir(exist_ok=True)
    hashes.mkdir(exist_ok=True)
    build=Path(os.environ["RUNNER_TEMP"])/"observer-chart"
    build.mkdir(exist_ok=True)
    rows={}
    metadata={"harness":head(workspace/"harness"),"providers":lock["providers"],
              "lock_sha256":sha(lockfile.read_bytes()),"modules":rows}
    def save(): (out/"receipt.json").write_text(json.dumps(metadata,indent=2)+"\n",encoding="utf-8")
    for rec in lock["modules"]:
        src=workspace/rec["provider"]/rec["path"]
        data=src.read_bytes()
        assert blob(data)==rec["blob"],rec
        name=rec["name"]
        relative=Path(*name.split(".")).with_suffix(".lean")
        (build/relative).parent.mkdir(exist_ok=True,parents=True)
        (build/relative).write_bytes(data)
        rows[name]={"source":rec,"sha256":sha(data)}
    save()
    api=runpy.run_path(str(loader))
    api["TEMP"].mkdir(exist_ok=True)
    lean=api["toolchain"]()
    os.environ["PATH"]=str(lean.parent)+os.pathsep+os.environ["PATH"]
    version=subprocess.check_output([lean,"--version"],text=True).strip()
    assert KERNEL in version and "version 4.33.1" in version
    with (out/"cache.log").open("wb") as f:
        subprocess.run([lean.parent/"lake.exe","exe","cache","get"],cwd=formal,
                       stdout=f,stderr=subprocess.STDOUT,check=True)
    packages=formal/".lake/packages"
    assert head(packages/"mathlib")==MATHLIB
    metadata.update(lean=version,mathlib=MATHLIB,formal=FORMAL,release=api["ASSET"])
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[build,formal/".lake/build/lib/lean",
            *sorted(packages.glob("*/.lake/build/lib/lean"))])),
            PATH=os.pathsep.join([os.environ["PATH"],*map(str,packages.glob("*/.lake/build/bin"))]))
    save()
    for rec in lock["modules"]:
        name=rec["name"]
        row=rows[name]
        unavailable=[d for d in rec["imports"] if rows[d].get("accepted")!=True]
        if unavailable:
            row["blocked"]=unavailable
            save()
            continue
        stem=Path(*name.split("."))
        relative=stem.with_suffix(".lean")
        cmd=[str(lean),"-j1","-s","65536","-o",str(stem.with_suffix(".olean")),str(relative)]
        row["command"],row["cwd"]=cmd,str(build)
        logpath=out/(name+".log")
        print("+",*cmd,flush=True)
        start=time.monotonic()
        with logpath.open("wb") as log:
            try:
                row["exit"]=subprocess.run(cmd,cwd=build,env=env,stdout=log,
                    stderr=subprocess.STDOUT,timeout=2400).returncode
            except subprocess.TimeoutExpired:
                row.update(exit=None,timeout=2400)
        data=logpath.read_bytes()
        log=data.decode("utf-8",errors="replace")
        print(log,flush=True)
        row.update(stdout_sha256=sha(data),seconds=round(time.monotonic()-start,3))
        source=(build/relative).read_text(encoding="utf-8")
        declarations=re.findall(r"^#print axioms (\S+)",source,re.M)
        actual=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
        audited=len(declarations)==len(actual) and all(a==d or a.endswith("."+d)
            for a,d in zip(actual,declarations))
        axioms=set()
        for ax in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",log):
            axioms.update(re.findall(r"[\w.]+",ax))
        row.update(declarations=actual,axioms=sorted(axioms))
        if rec["provider"]=="upstream":
            assert rec["blob"]=="dbd51d6176978b2a6a89be618e5deb0843295f57" and name=="OMAStatements.S_erdos_132"
            warnings_ok=all(re.search(r": warning: declaration uses (?:'sorry'|`sorry`)$",l.rstrip()) is not None for l in log.splitlines() if "warning:" in l)
        else:
            warnings_ok="warning:" not in log and not re.search(r"\b(?:sorry|admit|sorryAx|native_decide|axiom)\b",source)
        row["accepted"]=bool(row.get("exit")==0 and audited and not (axioms-STANDARD) and warnings_ok)
        if row["accepted"]:
            row["objects"]={}
            for obj in (build/stem.parent).glob(stem.name+".*"):
                if obj.suffix==".lean":continue
                dest=hashes/obj.relative_to(build)
                dest.parent.mkdir(exist_ok=True,parents=True)
                shutil.copyfile(obj,dest)
                row["objects"][dest.relative_to(hashes).as_posix()]=sha(dest.read_bytes())
        save()
    metadata["exit"]=int(any(not rows[n].get("accepted") for n in lock["targets"]))
    save()
    sys.exit(metadata["exit"])

if __name__=="__main__":
    main()
