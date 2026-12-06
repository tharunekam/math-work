"""Physically check and bind every signed original certificate for historical 1874."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import zipfile

def digest(data):
    return hashlib.sha256(data).hexdigest()
def same(data,expected):
    if digest(data)!=expected:raise ValueError("content SHA-256 mismatch")
    return data
def setup(source,out):
    global base,reduce,packet,manifest,engine,checker
    base=source/"research/math-fleet/workers/w117/ap-only-eight"
    reduce=base/"spectrum/reductions"
    packet=reduce/"positive-cohorts/local-original-211/kernel-1874"
    manifest=json.loads((packet/"original-1874.json").read_bytes())
    engine=out/"engine";engine.mkdir(parents=True,exist_ok=True)
    checker=base/"compile_module.py"
    prior=source/"research/math-fleet/workers/w117/chunk-verification/verified/linked-eight/original"
    with zipfile.ZipFile(io.BytesIO(same((prior/"eight.zip").read_bytes(),"c1af887febfca8d32cc60ca603e06960e08c4feb303a0950d6fef28f45faa755"))) as z:
        for name in ("KernelBridge.olean","OriginalBridge.olean"):
            (engine/name).write_bytes(z.read("formal/"+name))
        with tarfile.open(fileobj=io.BytesIO(z.read("evidence/link-evidence/linked-cut-objects.tar.xz")),mode="r:xz") as t:
            (engine/"PureCut.olean").write_bytes(t.extractfile("PureCut.olean").read())
    with zipfile.ZipFile(io.BytesIO(same((prior/"signed.zip").read_bytes(),"782a1589756b39f84fa651c63e19d1b29a3ac86974e59ffec22c59eae4ceab1d"))) as z:
        (engine/"SignedOfCut.olean").write_bytes(z.read("SignedOfCut.olean"))
    for m in ("SignedReplay","SignedOriginal"):
        shutil.copyfile(reduce/"lean"/(m+".lean"),engine/(m+".lean"))
    compile_modules(engine,["SignedReplay","SignedOriginal"])
def compile_modules(folder,names):
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(folder), str(engine),os.environ.get("LEAN_PATH","")]))
    subprocess.run([sys.executable,str(checker),*names],cwd=folder,env=env,check=True)
    for m in names:
        r=json.loads((folder/(m+".json")).read_bytes()); log=(folder/(m+".log")).read_text()
        assert r["exit"]==0 and r["source_head"]==os.environ["GITHUB_SHA"] and r["run_id"]==os.environ["GITHUB_RUN_ID"]
        assert r["stdout"]==log and "4.33.1" in r["lean"]
        assert digest((folder/(m+".lean")).read_bytes())==r["source_sha256"]
        assert digest((folder/(m+".olean")).read_bytes())==r["object_sha256"]
        for axioms in re.findall(r"depends on axioms: \[([^\]]*)\]",log):
            assert set(x.strip() for x in axioms.split(",") if x.strip())<={"Classical.choice","propext","Quot.sound"}
def original_tapes(source,ids):
    root=reduce/"positive-cohorts/local-original-211/archives/1874";rec=json.loads((root/"receipt.json").read_bytes())
    payload=b"".join(same((root/p["name"]).read_bytes(),p["sha256"]) for p in rec["parts"]);same(payload,manifest["local_zip_sha256"])
    prior=manifest["provider"]
    old_data=subprocess.run(["gh","api",f"/repos/tharunekam/math-work/actions/artifacts/{prior['id']}/zip"],capture_output=True,check=True).stdout
    with zipfile.ZipFile(io.BytesIO(payload)) as local,zipfile.ZipFile(io.BytesIO(same(old_data,prior["sha256"]))) as historical:
        for r in manifest["leaves"]:
            if r["id"] not in ids:continue
            if r["origin"]=="case1874":
                raw=gzip.decompress(local.read(r["member"]))
            else:
                inner=same(historical.read(r["member"]),r["member_sha256"])
                with zipfile.ZipFile(io.BytesIO(inner)) as z:raw=z.read("source.u16")
            yield r,same(raw,r["raw_sha256"])
def numbers(source,out,lane):
    sys.path.insert(0,str(reduce/"lean/exact87"))
    from generate import generate
    dest=out/"archives";dest.mkdir(exist_ok=True)
    ids=manifest["lanes"][lane];done=[]
    for r,raw in original_tapes(source,ids):
        key=r["lemma_key"];folder=out/key
        model=dict(id=key,formula_sha256=manifest["formula_sha256"],guard=r["guard"],raw_sha256=r["raw_sha256"],checked=r["checked"])
        a=generate(key,model,raw,folder)
        assert a["independently_checked_nodes"]==r["checked"]["nodes"]
        compile_modules(folder,a["modules"])
        path=dest/(key+".zip")
        with zipfile.ZipFile(path,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
            z.writestr("generation.json",json.dumps(a))
            for m in a["modules"]:
                for ext in ["lean","olean","log","json"]:
                    z.write(folder/(m+"."+ext),m+"."+ext)
        done.append(dict(id=r["id"],key=key,zip=path.name,sha256=digest(path.read_bytes()),words=a["independently_checked_nodes"],modules=len(a["modules"])))
        (dest/"partial.json").write_text(json.dumps(done,indent=2)+"\n")
    assert {r["id"] for r in done}==set(ids)
    (dest/"complete.json").write_text(json.dumps(dict(lane=lane,source=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],numeric=done),indent=2)+"\n")
def link(out,download):
    checked={}
    for summary in sorted(download.rglob("complete.json")):
        m=json.loads(summary.read_text());assert m["source"]==os.environ["GITHUB_SHA"] and m["run"]==os.environ["GITHUB_RUN_ID"]
        for item in m["numeric"]:
            key=item["key"];assert key not in checked
            expected=next(q for q in manifest["leaves"] if q["lemma_key"]==key)
            raw=same((summary.parent/item["zip"]).read_bytes(),item["sha256"])
            with zipfile.ZipFile(io.BytesIO(raw)) as z:
                g=json.loads(z.read("generation.json"))
                assert g["source_sha256"]==expected["raw_sha256"] and g["guard"]==expected["guard"] and g["independently_checked_nodes"]==expected["checked"]["nodes"]
                for name in g["modules"]:
                    r=json.loads(z.read(name+".json"))
                    assert r["exit"]==0 and r["source_head"]==m["source"] and r["run_id"]==m["run"]
                    assert same(z.read(name+".lean"),r["source_sha256"]) and z.read(name+".log").decode()==r["stdout"]
                    (engine/(name+".olean")).write_bytes(same(z.read(name+".olean"),r["object_sha256"]))
                checked[key]=item
    assert set(checked)=={q["lemma_key"] for q in manifest["leaves"]}
    assert sum(x["words"] for x in checked.values())==manifest["original_words"]==6010724
    for m in ["Canonical1874Assemble","AllCanonical1874"]:
        shutil.copyfile(packet/(m+".lean"),engine/(m+".lean"))
    compile_modules(engine,["Canonical1874Assemble","AllCanonical1874"])
    (out/"complete.json").write_text(json.dumps(dict(canonical_id=1874,statement="W117Canonical1874.original",signed_guard=manifest["guard"],raw_words=manifest["original_words"],leaves=checked,final=json.loads((engine/"AllCanonical1874.json").read_text()),ordinary_complete=True,whole_H4_proved=False),indent=2)+"\n")
if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("mode",choices=["numbers","link"]);a.add_argument("source",type=Path);a.add_argument("out",type=Path);a.add_argument("index")
    arg=a.parse_args();source=arg.source.resolve();out=arg.out.resolve();setup(source,out)
    if arg.mode=="numbers":numbers(source,out,int(arg.index))
    else:link(out,Path(arg.index).resolve())
