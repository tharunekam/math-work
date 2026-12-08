"""Authenticate and check the original observer interface with the reflection proof substituted."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import runpy
import shutil
import subprocess
import sys
import time

ROOT=Path("research/math-fleet/workers/w50/runs/20261204-erdos132/certificates/diameter-avoidance/twelve")
MATHLIB="0df444a360eaa60ab8c11dca51a86af692955474"
FORMAL="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
KERNEL="819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED={"propext","Quot.sound","Classical.choice"}


def git(repo,*args): return subprocess.check_output(["git","-C",repo,*args])
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def sha(b): return hashlib.sha256(b).hexdigest()
def local(name): return Path(*name.split("."))
def save(p,d): p.write_bytes((json.dumps(d,indent=2)+"\n").encode())


def prepare(args,lock,here,work):
    repositories={}
    def get(provider,path,expected):
        if args.blobs:
            cached=args.blobs/expected
            if cached.is_file():
                data=cached.read_bytes()
                assert blob(data)==expected,(path,expected)
                return data
        if provider not in repositories:
            repo=(args.workspace/provider)
            if not repo.is_dir():repo=args.upstream_repo if provider=="upstream" else args.research_repo
            if repo is None:raise ValueError("missing source repository for "+provider)
            data=git(repo,"ls-tree","-z","-r",lock["providers"][provider]["commit"])
            tree={}
            for item in data.split(b"\0"):
                if item:
                    meta,name=item.split(b"\t",1)
                    tree[name.decode("utf-8")]=meta.split()[2].decode()
            repositories[provider]=(repo,tree)
        repo,tree=repositories[provider]
        assert tree[PurePosixPath(path).as_posix()]==expected
        data=git(repo,"cat-file","blob",expected)
        assert blob(data)==expected
        return data

    if lock["generator_inputs"]:
        inputs=work/"generator-inputs"
        generated=work/"generated"
        generated.mkdir(exist_ok=True)
        materials=["CappedStarBank.lean","CappedActualObservers.lean",
            "witnesses/sparse-star-certificates.jsonl","witnesses/sparse_star_witness.py",
            "witnesses/circular_hints.py","witnesses/check_lean_witnesses.py",
            "witnesses/axes/axis-certificates.jsonl","witnesses/axes/generate_coverage.py"]
        for name in materials:
            path=inputs/name
            path.parent.mkdir(exist_ok=True,parents=True)
            key=(ROOT/name).as_posix()
            path.write_bytes(get("own",key,lock["generator_inputs"][key]))
        witnesses=inputs/"witnesses"
        subprocess.run([sys.executable,"-X","utf8","-I",witnesses/"axes/generate_coverage.py",generated],check=True)
        spec=importlib.util.spec_from_file_location("axis_render",witnesses/"check_lean_witnesses.py")
        renderer=importlib.util.module_from_spec(spec)
        spec.loader.exec_module(renderer)
        helper=here/"render_checked_witnesses.py"
        assert blob(helper.read_bytes())=="6e2a8bb93303a7f9100e07735d542e8c2bd16061"
        render=runpy.run_path(str(helper))["render_selected_page"]
        rows=[json.loads(v) for v in (witnesses/"axes/axis-certificates.jsonl").read_text().splitlines()]
        assert len(rows)==183
        for i in range(0,len(rows),8):
            name=f"AxisWitness{i//8:02d}"
            (generated/(name+".lean")).write_bytes(render(name,rows[i:i+8],renderer).encode("utf-8"))
        converter=here/"assemble_observers.py"
        assert blob(converter.read_bytes())=="135491195fa63e596c7ded950503a63b340d9ed0"
        subprocess.run([sys.executable,"-I",converter,inputs/"CappedActualObservers.lean",generated/"CappedActualObservers.lean"],check=True)
    else:
        assert lock["target"]=="Capped52FieldRoots" and not any(r[1]=="generated" for r in lock["modules"])
        generated=work/"unused-generated"
    parsed={}
    for name,provider,path,oid,deps in lock["modules"]:
        raw=(generated/path).read_bytes() if provider=="generated" else get(provider,path,oid)
        used_blob=blob(raw)
        if provider=="generated":
            assert blob(raw.replace(b"\r\n",b"\n"))==oid
            assert used_blob in {oid,lock["windows_generated_blobs"].get(name)},name
        else:assert used_blob==oid,(name,oid,used_blob)
        text=raw.decode("utf-8")
        tokens=re.findall(r"\b(?:sorry|admit|sorryAx|axiom|native_decide)\b",text)
        if provider=="upstream":
            assert name=="OMAStatements.S_erdos_132" and used_blob=="dbd51d6176978b2a6a89be618e5deb0843295f57" and tokens==["sorry"]
        else:assert not tokens,(name,tokens)
        extracted=list(dict.fromkeys(word for group in re.findall(r"^(?:(?:public|meta)\s+)*import\s+([^\n]+)",text,re.M)
                   for word in group.split("--")[0].split()
                   if word != "all" and word.split(".")[0] not in {"Mathlib","Init","Lean","Std","Batteries","Aesop","Qq"}))
        assert extracted==deps and set(deps)<=parsed.keys(),(name,deps,extracted)
        dest=work/(str(local(name))+".lean")
        dest.parent.mkdir(exist_ok=True,parents=True)
        dest.write_bytes(raw)
        parsed[name]={"source_blob":used_blob,"sha256":sha(raw),"imports":deps}
    expected={"CappedActualObservers":371,"Capped52FieldRoots":151}
    assert len(parsed)==expected[lock["target"]] and next(reversed(parsed))==lock["target"]
    return parsed


OBJECT_SUFFIXES=(".olean",".olean.private",".olean.server",".ir",".ir.sig",".ilean")


def restore_objects(cache,work,name,files,folder="objects"):
    stem=local(name).as_posix()
    main=stem+".olean"
    allowed={stem+suffix for suffix in OBJECT_SUFFIXES}
    if not isinstance(files,dict) or main not in files or not set(files)<=allowed:
        return False
    staged={}
    for path,digest in files.items():
        try:
            data=(cache/folder/path).read_bytes()
        except OSError:
            return False
        if sha(data)!=digest:
            return False
        staged[path]=data
    for path,data in staged.items():
        (work/path).write_bytes(data)
    return True


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--manifest",choices=["reflection-proof-sources.json","field-roots-sources.json"],
                        default="reflection-proof-sources.json")
    parser.add_argument("--workspace",type=Path,default=Path.cwd())
    parser.add_argument("--blobs",type=Path,help="Optional exact Git blobs, named by their locked SHA-1")
    parser.add_argument("--research-repo",type=Path)
    parser.add_argument("--upstream-repo",type=Path)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--sources-only",action="store_true")
    parser.add_argument("--lean",type=Path)
    parser.add_argument("--formal",type=Path)
    parser.add_argument("--cache",type=Path,action="append",default=[])
    args=parser.parse_args()
    out=args.output.resolve()
    work=out/"build"
    work.mkdir(exist_ok=True,parents=True)
    here=Path(__file__).resolve().parent
    lockfile=here/args.manifest
    lock=json.loads(lockfile.read_bytes())
    sources=prepare(args,lock,here,work)
    metadata={"sources":sources,"providers":lock["providers"],"lock_sha256":sha(lockfile.read_bytes())}
    save(out/"source-audit.json",metadata)
    if args.sources_only:
        print(f"Verified {len(sources)} source blobs and dependency edges for {lock['target']}.")
        return
    if not args.lean or not args.formal:raise ValueError("--lean and --formal are required for a kernel grade")
    lean=args.lean.resolve()
    formal=args.formal.resolve()
    assert git(formal,"rev-parse","HEAD").decode().strip()==FORMAL
    assert git(formal/".lake/packages/mathlib","rev-parse","HEAD").decode().strip()==MATHLIB
    packages=formal/".lake/packages"
    env=dict(os.environ,PATH=os.pathsep.join([str(lean.parent),os.environ["PATH"]]),
             LEAN_PATH=os.pathsep.join(map(str,[work,formal/".lake/build/lib/lean",*sorted(packages.glob("*/.lake/build/lib/lean"))])))
    version=subprocess.check_output([lean,"--version"],text=True,env=env).strip()
    assert KERNEL in version and "version 4.33.1" in version
    caches=[]
    for directory in args.cache:
        try:
            previous=json.loads((directory/"receipt.json").read_bytes())
        except (OSError,ValueError):
            continue
        if not isinstance(previous,dict) or previous.get("lean")!=version or not isinstance(previous.get("modules"),dict):
            continue
        if "harness" in previous:
            locked=previous.get("harness")=="84313e7623e5630fc8c949bfff5b9404fd664dc4" and previous.get("mathlib")==MATHLIB
        else:
            locked=previous.get("commit") in {"f315e8407e8b04f071acc1c719d55f29757ae564","31c0b2f53b2991d8941772dbed2c6079d2e77d60","6fbe6965928e2db04a1d03c8437e8d4af09bc8ce"}
        if locked:
            caches.append((directory,previous["modules"],"objects"))
        elif (directory/"grade-run.json").is_file():
            grade=json.loads((directory/"grade-run.json").read_bytes())
            producers={"48056704794":"69da6876578a3ab9063fa526dda45dcd804692f2",
                       "48019401431":"f41958c82e5714ff0c03ebd3baa1ad864f3adb1b",
                       "48019095981":"ff2d43140ef82d750464aec0c2acdb2a2ed16aa4",
                       "48024236027":"49bc56df365d9cdfdb071343cb7bd92acce1c8e0"}
            if (grade.get("harness")!=producers.get(str(grade.get("run"))) or not grade.get("harness")
                    or grade.get("lean")!=version or previous.get("formal")!=FORMAL or previous.get("mathlib")!=MATHLIB):
                continue
            bank={}
            for module,record in previous["modules"].items():
                if module not in sources or not record.get("accepted"):
                    continue
                stem=local(module).as_posix()
                main=directory/"build"/(stem+".olean")
                if not main.is_file() or sha(main.read_bytes())!=record.get("olean_sha256"):
                    continue
                if not set(record.get("axioms",[]))<=ALLOWED:
                    continue
                files={stem+s:sha(p.read_bytes()) for s in OBJECT_SUFFIXES
                       if (p:=directory/"build"/(stem+s)).is_file()}
                bank[module]={**record,"objects":files}
            caches.append((directory,bank,"build"))
    reports={}
    columns={"lean":version,"formal":FORMAL,"mathlib":MATHLIB,"lock_sha256":metadata["lock_sha256"],"modules":reports}
    requested=os.environ.get("W50_OBSERVER_MODULES","").split()
    selected=set(requested)
    if selected:
        missing=selected-sources.keys()
        if missing:
            raise ValueError("unrecognized observer module(s) "+str(sorted(missing)))
        for module in reversed(sources):
            if module in selected:
                selected.update(sources[module]["imports"])
        columns["requested_modules"]=requested
    for name,source in sources.items():
        if selected and name not in selected:
            continue
        src=work/(str(local(name))+".lean")
        row=reports[name]={"source_sha256":source["sha256"]}
        if any(not reports[d].get("accepted") for d in source["imports"]):
            row["blocked"]=[d for d in source["imports"] if not reports[d].get("accepted")]
            save(out/"receipt.json",columns)
            continue
        for suffix in OBJECT_SUFFIXES:
            (work/(str(local(name))+suffix)).unlink(missing_ok=True)
        restored=False
        for cache,bank,folder in caches:
            old=bank.get(name,{})
            if not old.get("accepted") or old.get("source_sha256",old.get("sha256"))!=source["sha256"]:continue
            if any(bank.get(d,{}).get("objects",{}).get(local(d).as_posix()+".olean")!=reports[d]["olean_sha256"]
                   for d in source["imports"]):continue
            files=old.get("objects",{})
            if not restore_objects(cache,work,name,files,folder):continue
            row.update(accepted=True,from_cache=str(cache),olean_sha256=files[local(name).as_posix()+".olean"],
                       declarations=old.get("declarations",[]),axioms=old.get("axioms",[]))
            restored=True
            break
        if restored:
            save(out/"receipt.json",columns)
            continue
        rel=src.relative_to(work)
        obj=Path(str(local(name))+".olean")
        cmd=[str(lean),"-j1","-s","65536","-o",str(obj),str(rel)]
        logpath=out/(name+".log")
        print("+",*cmd,flush=True)
        start=time.monotonic()
        with logpath.open("wb") as handle:
            code=subprocess.run(cmd,cwd=work,env=env,stdout=handle,stderr=subprocess.STDOUT).returncode
        text=logpath.read_text(encoding="utf-8",errors="replace")
        required=re.findall(r"^#print axioms (\S+)",src.read_text(encoding="utf-8"),re.M)
        actual=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",text,re.M)
        axioms={v for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",text) for v in re.findall(r"[\w.]+",group)}
        good=code==0 and len(required)==len(actual) and all(n==d or n.endswith("."+d) for n,d in zip(actual,required)) and not (axioms-ALLOWED)
        if source["source_blob"]=="dbd51d6176978b2a6a89be618e5deb0843295f57":
            good=good and all(re.search(r": warning: declaration uses (?:'sorry'|`sorry`)$",l.rstrip()) is not None for l in text.splitlines() if "warning:" in l)
        else:good=good and "warning:" not in text and "sorryAx" not in text
        row.update(exit=code,accepted=bool(good),command=cmd,cwd=str(work),seconds=round(time.monotonic()-start,3),
                   stdout_sha256=sha(logpath.read_bytes()),axioms=sorted(axioms),declarations=actual)
        if good:row["olean_sha256"]=sha((work/obj).read_bytes())
        print(text,flush=True)
        save(out/"receipt.json",columns)
    if requested:
        columns["exit"]=int(any(not reports[module].get("accepted") for module in requested))
    else:
        target=reports[lock["target"]]
        columns["exit"]=int(not target.get("accepted") or set(target.get("declarations",[]))!=set(lock["theorems"]))
    save(out/"receipt.json",columns)
    sys.exit(columns["exit"])


if __name__=="__main__":
    main()
