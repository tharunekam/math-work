"""Stock Lean replay of all 2,892 archived contiguous cases, then the adjacent-half theorem."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1,sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"extrema"))
from check import BASE,COMPILER,PIN,audit,imports,kernel
from assemble import render
from corpus import classify,load
from packed import generate

LANES=24
NAME="Erdos142Interval90.AdjacentHalves."
ORIGINAL_ARCHIVE="6bcad1323be092c2a6788d410e2c672236ca67c9"

def setup(prior,build):
    blob=(prior/"adaptive/beyond48/family23.zip").read_bytes()
    assert sha1(b"blob "+str(len(blob)).encode()+b"\0"+blob).hexdigest()==ORIGINAL_ARCHIVE
    cases=load(blob)
    stats,_=classify(cases)
    assert stats==json.loads((HERE/"lifted-duals.json").read_bytes())
    pages,groups=generate(cases,build)
    written=set()
    def prepare(name):
        if name in written or name=="Std":return
        if name in BASE:
            rel,oid=BASE[name];src=(prior/rel).read_bytes()
            assert sha1(b"blob "+str(len(src)).encode()+b"\0"+src).hexdigest()==oid
            if name=="AffineCover":
                old="cases e : s i <;> by_cases f : i ∈ points r <;> simp [coefficient, e, f]".encode()
                assert src.count(old)==1
                src=src.replace(old,old.replace(b"coefficient, e, f",b"coefficient, f"))
            (build/(name+".lean")).write_bytes(src)
        else:
            shutil.copyfile(HERE/(name+".lean"),build/(name+".lean"))
        for dep in imports(build/(name+".lean")):prepare(dep)
        kernel(build,name);written.add(name)
    for name in ["DigitCover","AdjacentAssembly","AdjacentBank"]:prepare(name)
    with ThreadPoolExecutor(2) as pool:list(pool.map(lambda n:kernel(build,n),pages))
    return dict(worker=os.environ["GITHUB_SHA"],source_archive=ORIGINAL_ARCHIVE,original=stats,
                atoms=len(pages),groups=groups,lanes=LANES,masks=sorted(cases))

def build_lane(build,plan,lane):
    groups=plan['groups'];n=len(groups)
    first=lane*n//LANES;stop=(lane+1)*n//LANES
    names=groups[first:stop];root=f"AdjacentShard{lane:02}"
    for name in names:kernel(build,name)
    render(names,build,root);kernel(build,root)
    decl=audit(build,"Audit"+root,[(root,NAME+root+".family")])
    return dict(lane=lane,first=first,stop=stop,modules=names+[root],axioms=decl)

def save(path,data):path.write_text(json.dumps(data,indent=2)+"\n")

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument("mode",choices=["base","lane","join"])
    parser.add_argument("prior",type=Path);parser.add_argument("build",type=Path);parser.add_argument("--lane",type=int)
    args=parser.parse_args();b=args.build.resolve();b.mkdir(parents=True,exist_ok=True)
    lean=subprocess.check_output(["lean","+"+PIN,"--version"],text=True).strip();assert COMPILER in lean
    if args.mode=="base":
        save(b/"plan.json",setup(args.prior.resolve(),b));(b/"compiler.txt").write_text(lean+"\n")
    else:
        plan=json.loads((b/"plan.json").read_bytes());assert plan['worker']==os.environ["GITHUB_SHA"]
        if args.mode=="lane":
            assert 0<=args.lane<LANES
            result=build_lane(b,plan,args.lane)
            save(b/(f"lane{args.lane:02}.json"),result)
            import tarfile
            with tarfile.open(f"adjacent-lane-{args.lane:02}.tar.gz","w:gz",compresslevel=2) as bundle:
                for m in result["modules"]:
                    for ext in [".lean",".olean",".log",".command"]:
                        path=b/(m+ext);bundle.add(path,arcname=path.name)
                for path in [b/("Audit"+result["modules"][-1]+".jsonl"),b/f"lane{args.lane:02}.json"]:bundle.add(path,arcname=path.name)
        else:
            lanes=[json.loads((b/f"lane{k:02}.json").read_bytes()) for k in range(LANES)]
            assert [n for l in lanes for n in l["modules"][:-1]]==plan['groups']
            roots=[l['modules'][-1] for l in lanes]
            root="AdjacentCatalogue";render(roots,b,root,plan['masks']);kernel(b,root)
            verdict=audit(b,"AuditAdjacentCatalogue",[(root,NAME+root+".upper")])
            save(b/"checker-result.json",dict(worker=plan["worker"],compiler=lean,pinned_archive=ORIGINAL_ARCHIVE,
                   numeric=plan["original"],groups=len(plan['groups']),shards=LANES,axioms=verdict,
                   sorted_mask_sha256=sha256(("\n".join(map(str,plan["masks"]))+"\n").encode()).hexdigest(),exit_status=0))
