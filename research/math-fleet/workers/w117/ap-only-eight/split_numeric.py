"""Preserve the authenticated numerical certificate byte for byte while resetting Lean between blocks of 12 cuts."""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import zipfile

TOTAL = 1463
OLD = "e4beba402c4a91aa744298ff521a2a496f78160f"
BASIS = "c5e33f01b1cd73d0cffdc85c0c986e0a657c9104c6d3ddd09234e102801b4c32"
def sha(x):
    return hashlib.sha256(x).hexdigest()
def declarations(src):
    found = re.findall(r"(?m)^theorem step(\d+) [^\n]*\n  refuteChunk [^\n]+\n", src)
    spans = re.findall(r"(?m)^theorem step\d+ [^\n]*\n  refuteChunk [^\n]+\n", src)
    assert spans and len(spans)==len(found)==src.count("theorem step")
    return list(zip(map(int,found),spans))
def parts(name,src):
    decl = declarations(src)
    header = src[:src.index("theorem step")]
    out = {}
    for i in range(0,len(decl),12):
        name_i = f"{name}Part{i//12:02}"
        group = decl[i:i+12]
        out[name_i] = header + "".join(s for _,s in group) + "end GreenAP256\n" + "".join(f"#print axioms GreenAP256.step{x}\n" for x in dict.fromkeys([group[0][0],group[-1][0]]))
    aggregator = "".join(f"import {p}\n" for p in out) + f"#print axioms GreenAP256.step{decl[0][0]}\n"
    return out, aggregator
def compile_modules(names):
    subprocess.run([sys.executable,"compile_module.py",*names],check=True)
def check_mod(directory,name,src,head):
    src_bytes=(directory/(name+".lean")).read_bytes()
    assert src_bytes==src.encode() and (directory/(name+".olean")).is_file()
    receipt=json.loads((directory/(name+".json")).read_bytes())
    log=(directory/(name+".log")).read_text()
    assert receipt["source_head"]==head and receipt["exit"]==0 and receipt["source_sha256"]==sha(src_bytes)
    assert receipt["object_sha256"]==sha((directory/(name+".olean")).read_bytes()) and receipt["stdout"]==log
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in receipt["lean"]
    assert not any(s in log for s in ("error:", "warning:", "sorryAx", "Lean.ofReduceBool"))
    return receipt
def read_basis(archive):
    assert sha(archive.read_bytes())==BASIS
    return zipfile.ZipFile(archive)
def copy_files(fr,to,name):
    for ext in ("lean","olean","json","log"):
        shutil.copyfile(fr/f"{name}.{ext}",to/f"{name}.{ext}")
def run_one(shard):
    base=Path.cwd();dest=base.parent/"checked";dest.mkdir(exist_ok=True)
    z=read_basis(base.parent/"basis.zip")
    name=f"APShard{int(shard):02}";src=z.read(name+".lean").decode()
    blocks,facade=parts(name,src)
    for n,s in blocks.items():(base/(n+".lean")).write_text(s)
    (base/(name+".lean")).write_text(facade)
    compile_modules([*blocks,name])
    for n,s in [*blocks.items(),(name,facade)]:
        check_mod(base,n,s,os.environ["GITHUB_SHA"]);copy_files(base,dest,n)
    result={"name":name,"mode":"split","head":os.environ["GITHUB_SHA"],"original_source_sha256":sha(src.encode()),
            "cuts":[i for i,_ in declarations(src)],"blocks":list(blocks)}
    (dest/(name+"-split.json")).write_text(json.dumps(result,indent=2)+"\n")
def verify_package(directory,basis,head,allow_old):
    z=read_basis(basis)
    partition=json.loads(z.read("partition.json"))
    assert (partition["true_AP_words"],partition["chunk_count"],partition["root_cut"])==(201363,TOTAL,1462)
    sources={}; ids=[];receipts={}
    for n in ["APCore","APStates"]:
        receipts[n]=check_mod(directory,n,z.read(n+".lean").decode(),OLD)
    for i in range(16):
        n=f"APShard{i:02}";src=z.read(n+".lean").decode();assert sha(src.encode())==partition["sha256"][n+".lean"]
        ids += [k for k,_ in declarations(src)]
        if (directory/(n+"-split.json")).is_file():
            m=json.loads((directory/(n+"-split.json")).read_bytes());blocks,facade=parts(n,src)
            assert m=={"name":n,"mode":"split","head":head,"original_source_sha256":sha(src.encode()),"cuts":[k for k,_ in declarations(src)],"blocks":list(blocks)}
            for a,t in [*blocks.items(),(n,facade)]:receipts[a]=check_mod(directory,a,t,head)
        else:
            assert allow_old
            receipts[n]=check_mod(directory,n,src,OLD)
    assert sorted(ids)==list(range(TOTAL))
    return z,receipts
def join(directory,basis,head):
    z,receipts=verify_package(directory,basis,head,True)
    n="APJoined"; src=z.read(n+".lean").decode()
    assert (directory/(n+".lean")).read_text()==src
    compile_modules([n])
    receipts[n]=check_mod(directory,n,src,head)
    assert "'GreenAP256.templateEight' depends on axioms: [propext, Quot.sound]" in receipts[n]["stdout"]
    return receipts
def restore(archive,digest,head,out):
    assert sha(archive.read_bytes())==digest.removeprefix("sha256:")
    out.mkdir(exist_ok=True,parents=True)
    with zipfile.ZipFile(archive) as z:
        for n in z.namelist():
            assert Path(n).name==n
            (out/n).write_bytes(z.read(n))
    base,receipts=verify_package(out,out/"basis.zip",head,True)
    receipts["APJoined"]=check_mod(out,"APJoined",base.read("APJoined.lean").decode(),head)
    assert "'GreenAP256.templateEight' depends on axioms: [propext, Quot.sound]" in receipts["APJoined"]["stdout"]
    print(json.dumps({"verified_cuts":TOTAL,"verified_modules":len(receipts),"true_original_steps":201363,
       "basis_head":OLD,"numerical_head":head,"numerical_archive_sha256":sha(archive.read_bytes()),
       "objects":{n:rec["object_sha256"] for n,rec in receipts.items()}},indent=2))
if __name__=="__main__":
    mode,*args=sys.argv[1:]
    if mode=="one":run_one(args[0])
    elif mode=="join":
        receipts=join(Path.cwd(),Path("basis.zip"),os.environ["GITHUB_SHA"])
        Path("verified-modules.json").write_text(json.dumps({m:{"object_sha256":r["object_sha256"],"elapsed":r["elapsed_seconds"]} for m,r in receipts.items()},indent=2)+"\n")
    elif mode=="restore":restore(Path(args[0]),args[1],args[2],Path(args[3]))
    else:raise ValueError(mode)
