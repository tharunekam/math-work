"""Independently kernel-check a recent original guard and the four-red structural join."""
import argparse
import gzip
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import shutil
import sys
import zipfile

def sha(data):return hashlib.sha256(data).hexdigest()
def main(source,out,mode):
    p=source/"research/math-fleet/workers/w117/ap-only-eight/spectrum/reductions"
    base=p/"positive-cohorts/local-original-211"
    spec=importlib.util.spec_from_file_location("physical",base/"kernel-1874/ordinary1874.py")
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    out.mkdir(exist_ok=True,parents=True);module.setup(source,out);engine=module.engine
    if mode=="four":
        name="GlobalFour166Assembly"
        shutil.copyfile(p/"positive-cohorts/global-four-166"/(name+".lean"),engine/(name+".lean"))
        module.compile_modules(engine,[name])
        print("CONDITIONAL_ORIGINAL_JOIN",name,103,62,flush=True)
        return
    arc=base/"archives/992"
    rec=json.loads((arc/"receipt.json").read_bytes())
    payload=b"".join(module.same((arc/r["name"]).read_bytes(),r["sha256"]) for r in rec["parts"])
    module.same(payload,"a8b44f58b3a1618a6e9e5fa7255dcb466f4d57a0feda2290d6f9d38c62cb3740")
    summary=json.loads((base/"checked/992/source-replay.json").read_bytes())
    archives=out/"archives";archives.mkdir(exist_ok=True)
    sys.path.insert(0,str(p/"lean/exact87"))
    from generate import generate
    done=[]
    with zipfile.ZipFile(io.BytesIO(payload)) as z:
        assert json.loads(z.read("summary.json"))==summary
        for i,r in enumerate(summary["children"]):
            key=f"Case992Leaf{i:02d}";folder=out/key;packed=z.read(f"{r['pick']}.u16.gz")
            module.same(packed,r["gzip_sha256"])
            raw=module.same(gzip.decompress(packed),r["raw_sha256"])
            model=dict(id=key,formula_sha256=summary["source_sha256"],guard=r["seed"],raw_sha256=r["raw_sha256"],checked=r["replay"])
            a=generate(key,model,raw,folder)
            assert a["independently_checked_nodes"]==r["replay"]["nodes"] and a["source_sha256"]==r["raw_sha256"]
            module.compile_modules(folder,a["modules"])
            dest=archives/(key+".zip")
            with zipfile.ZipFile(dest,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=6) as saved:
                saved.writestr("generation.json",json.dumps(a))
                for m in a["modules"]:
                    for ext in ["lean","olean","log","json"]:
                        saved.write(folder/(m+"."+ext),m+"."+ext)
                    shutil.copyfile(folder/(m+".olean"),engine/(m+".olean"))
            done.append(dict(key=key,pick=r["pick"],words=r["replay"]["nodes"],signed_guard=r["seed"],raw_sha256=r["raw_sha256"],capsule_sha256=sha(dest.read_bytes()),modules=len(a["modules"])))
            (out/"partial.json").write_text(json.dumps(done,indent=2)+"\n")
    assert len(done)==9 and sum(z["words"] for z in done)==803760
    for m in ["Canonical992Assemble","AllCanonical992"]:
        shutil.copyfile(base/"kernel-992"/(m+".lean"),engine/(m+".lean"))
    module.compile_modules(engine,["Canonical992Assemble","AllCanonical992"])
    result=dict(canonical=992,original_guard=summary["guard"],ordinary_complete=True,whole_H4_proved=False,inputs=done,final=json.loads((engine/"AllCanonical992.json").read_bytes()))
    (out/"complete.json").write_text(json.dumps(result,indent=2)+"\n")
    print("KERNEL_ORIGINAL",992,"W117Canonical992.original",803760,flush=True)
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("source",type=Path);ap.add_argument("out",type=Path);ap.add_argument("mode",choices=["four","case"])
    a=ap.parse_args();main(a.source.resolve(),a.out.resolve(),a.mode)
