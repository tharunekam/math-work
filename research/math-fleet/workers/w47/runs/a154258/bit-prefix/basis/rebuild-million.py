"""Rebuild the complete elementary million-input proof in an isolated directory from Lean source."""
import argparse
from contextlib import nullcontext
import hashlib
import json
import os
from pathlib import Path
import re
from runpy import run_path
import shutil
import subprocess
import tempfile

a=argparse.ArgumentParser(description=__doc__)
a.add_argument("bit_prefix",type=Path)
a.add_argument("periodic_mask",type=Path)
a.add_argument("geometric_mask",type=Path)
a.add_argument("--lean",required=True)
a.add_argument("--source-commit",required=True)
a.add_argument("--receipt",type=Path,required=True)
a.add_argument("--build-dir",type=Path)
opt=a.parse_args()
assert re.fullmatch("[0-9a-f]{40}",opt.source_commit)
base=opt.bit_prefix.resolve()
basis=base/"basis"
sources=[opt.periodic_mask,base/"ShiftBits.lean",base/"BitSieveData.lean",base/"BitFactors.lean",
         base/"CorePrefix.lean",base/"BitWords1000000.lean",opt.geometric_mask,base/"DivisorBasis.lean"]
sources.extend(basis/f"TrialGroup{i:02d}.lean" for i in range(21))
sources += [basis/"BasisSmall.lean",basis/"BasisAggregate.lean"]
sources.extend(basis/f"BasisRange{i:02d}.lean" for i in range(32))
sources += [basis/"TrialMillion.lean",basis/"CoverMillion.lean",basis/"CoreBasisMillion.lean"]
compiler=shutil.which(opt.lean)
assert compiler is not None
version=subprocess.check_output([compiler,"--version"],text=True).strip()
assert "4.33.1" in version and "819816b2" in version
record={"source_commit":opt.source_commit,"range":[5,1000000],"lean":version,"modules":[]}
stdlib=os.environ.get("PINNED_CORE_PATH")
old_modules=[]
if opt.build_dir:
    opt.build_dir.mkdir(parents=True,exist_ok=True)
    if opt.receipt.exists():
        old=json.loads(opt.receipt.read_text())
        assert old["source_commit"]==opt.source_commit and old["lean"]==version
        old_modules=old["modules"]
    elif any(opt.build_dir.iterdir()):
        raise SystemExit("Choose an empty directory for a fresh build")
    folder=nullcontext(str(opt.build_dir.resolve()))
else:
    folder=tempfile.TemporaryDirectory()
with folder as raw:
    root=Path(raw)
    original=base/"BitWords1000000.lean"
    parts=root/"word-sources"
    partition=run_path(str(basis/"partition-words.py"))["partition"]
    names=partition(original, parts)
    record["word_partition"]={"original_source_sha256":hashlib.sha256(original.read_bytes()).hexdigest(),
                              "transformation":"16 named subexpressions; exact inlining was checked"}
    i=sources.index(original)
    sources[i:i+1]=[parts/(name+".lean") for name in names]+[parts/original.name]
    env=dict(os.environ)
    env["LEAN_PATH"]=str(root)+(os.pathsep+stdlib if stdlib else "")
    record["lean_path"]=env["LEAN_PATH"]
    def products(name):
        return {f.name:hashlib.sha256(f.read_bytes()).hexdigest()
                for f in sorted(root.glob(name+".*"))
                if f.suffix in {".olean",".private",".server",".ir",".sig"}}
    can_resume=True
    for idx,fname in enumerate(sources):
        name=fname.stem
        dest=root/fname.name
        shutil.copyfile(fname,dest)
        source=dest.read_bytes()
        assert not re.search(rb"\b(sorry|admit|axiom|native_decide)\b",source)
        cmd=[compiler,"-j1","-DautoImplicit=false","--root="+str(root),"-o",str(root/(name+".olean")),str(dest)]
        previous=old_modules[idx] if idx<len(old_modules) else {}
        if (can_resume and previous.get("verified") and previous["name"]==name
            and previous["source_sha256"]==hashlib.sha256(source).hexdigest()
            and previous["command"]==cmd and previous.get("products")==products(name)):
            record["modules"].append(previous)
            continue
        can_resume=False
        result=subprocess.run(cmd,env=env,capture_output=True,text=True)
        out=result.stdout+result.stderr
        obj=root/(name+".olean")
        ok=result.returncode==0 and obj.is_file() and not re.search(r"sorryAx|warning:|error:",out)
        for decl in re.findall(r"depends on axioms: \[([^\]]*)\]",out):
            assert set(x.strip() for x in decl.split(",") if x.strip()) <= {"propext","Classical.choice","Quot.sound"}
        rec=dict(name=name,command=cmd,source_sha256=hashlib.sha256(source).hexdigest(),
                 exit=result.returncode,stdout=result.stdout,stderr=result.stderr,verified=bool(ok))
        if ok:
            rec["olean_sha256"]=hashlib.sha256(obj.read_bytes()).hexdigest()
            rec["products"]=products(name)
        record["modules"].append(rec)
        opt.receipt.write_text(json.dumps(record,indent=2)+"\n")
        print(name,result.returncode,flush=True)
        if not ok:raise SystemExit(out or "Compiler terminated")
record["complete"]=True
opt.receipt.write_text(json.dumps(record,indent=2)+"\n")
