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
import struct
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
a.add_argument("--mathlib-path",help="Pinned Mathlib library paths for the exact upstream wrapper")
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
if opt.mathlib_path:
    sources.extend([base/"CoreMathlib.lean",basis/"ExactBasisMillion.lean"])
compiler=shutil.which(opt.lean)
assert compiler is not None
version=subprocess.check_output([compiler,"--version"],text=True).strip()
assert "4.33.1" in version and "819816b2" in version
libdir=Path(subprocess.check_output([compiler,"--print-libdir"],text=True).strip())
with (libdir/"Init"/"Prelude.olean").open("rb") as reference:
    pinned_header=reference.read(80)
assert pinned_header.startswith(b"olean\x02\x014.33.1\0") and b"819816b2" in pinned_header
product_suffixes=(".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")

def checked_products(root, name):
    """Validate every compacted region, even when Lean previously returned zero."""
    hashes={}
    sizes={}
    for suffix in product_suffixes:
        path=root/(name+suffix)
        data=path.read_bytes()
        if len(data)<104 or len(data)%8 or data[:80]!=pinned_header:
            raise ValueError(f"Invalid pinned Lean header or size in {path.name} ({len(data)} bytes)")
        base_address, root_address=struct.unpack_from("<QQ",data,80)
        root_offset=root_address-base_address
        if base_address==0 or root_offset%8 or not 96<=root_offset<len(data):
            raise ValueError(f"Root address outside the compacted region in {path.name}")
        hashes[path.name]=hashlib.sha256(data).hexdigest()
        sizes[path.name]=len(data)
    return hashes,sizes

def write_receipt(path, value):
    """Keep the last complete checkpoint if the filesystem fills during a write."""
    with tempfile.NamedTemporaryFile("w",dir=path.parent,delete=False) as handle:
        pending=Path(handle.name)
        try:
            json.dump(value,handle,indent=2)
            handle.write("\n")
            handle.flush()
            os.fsync(handle.fileno())
        except BaseException:
            pending.unlink(missing_ok=True)
            raise
    try:
        os.replace(pending,path)
    finally:
        pending.unlink(missing_ok=True)
record={"source_commit":opt.source_commit,"range":[5,1000000],"lean":version,"modules":[]}
stdlib=os.environ.get("PINNED_CORE_PATH")
old_modules=[]
if opt.build_dir:
    opt.build_dir.resolve().mkdir(parents=True,exist_ok=True)
    if opt.receipt.exists():
        old=json.loads(opt.receipt.read_text())
        assert old["source_commit"]==opt.source_commit and old["lean"]==version
        old_modules=old["modules"]
    elif any(opt.build_dir.iterdir()):
        raise SystemExit("Choose an empty directory for a fresh build")
    folder=nullcontext(str(opt.build_dir.absolute()))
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
    can_resume=True
    for idx,fname in enumerate(sources):
        name=fname.stem
        if name in {"CoreMathlib","ExactBasisMillion"}:
            env["LEAN_PATH"]=str(root)+os.pathsep+opt.mathlib_path
            record["mathlib_path"]=env["LEAN_PATH"]
        dest=root/fname.name
        shutil.copyfile(fname,dest)
        source=dest.read_bytes()
        assert not re.search(rb"\b(sorry|admit|axiom|native_decide)\b",source)
        cmd=[compiler,"-j1","-DautoImplicit=false","--root="+str(root),"-o",str(root/(name+".olean")),str(dest)]
        previous=old_modules[idx] if idx<len(old_modules) else {}
        if (can_resume and previous.get("verified") and previous.get("name")==name
            and previous.get("source_sha256")==hashlib.sha256(source).hexdigest()
            and previous.get("command")==cmd):
            try:
                hashes,sizes=checked_products(root,name)
            except (OSError,ValueError) as error:
                print(f"Rebuilding {name}: {error}",flush=True)
            else:
                if previous.get("products")==hashes and previous.get("olean_sha256")==hashes[name+".olean"]:
                    record["modules"].append(dict(previous,product_sizes=sizes))
                    continue
        can_resume=False
        for suffix in product_suffixes:
            (root/(name+suffix)).unlink(missing_ok=True)
        result=subprocess.run(cmd,env=env,capture_output=True,text=True)
        out=result.stdout+result.stderr
        ok=result.returncode==0 and not re.search(r"sorryAx|warning:|error:",out)
        validation_error=None
        if ok:
            try:
                hashes,sizes=checked_products(root,name)
            except (OSError,ValueError) as error:
                validation_error=str(error)
                ok=False
        for decl in re.findall(r"depends on axioms: \[([^\]]*)\]",out):
            assert set(x.strip() for x in decl.split(",") if x.strip()) <= {"propext","Classical.choice","Quot.sound"}
        rec=dict(name=name,command=cmd,source_sha256=hashlib.sha256(source).hexdigest(),
                 exit=result.returncode,stdout=result.stdout,stderr=result.stderr,verified=bool(ok))
        if ok:
            rec.update(olean_sha256=hashes[name+".olean"],products=hashes,product_sizes=sizes)
        if validation_error:
            rec["product_error"]=validation_error
        record["modules"].append(rec)
        write_receipt(opt.receipt,record)
        print(name,result.returncode,flush=True)
        if not ok:raise SystemExit(validation_error or out or "Compiler terminated")
    for module in record["modules"]:
        hashes,sizes=checked_products(root,module["name"])
        if hashes!=module["products"] or sizes!=module["product_sizes"]:
            raise SystemExit(f"Build products changed after verification: {module['name']}")
record["complete"]=True
write_receipt(opt.receipt,record)
