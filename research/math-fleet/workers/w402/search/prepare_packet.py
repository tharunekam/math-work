"""Reproduce the complete W402 case packet for isolated upstream checker runs."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile

from reduction_packet import REDUCTION
from stream_certificate import verify_archive
from publication_ears import build

EXPECTED={
    (2,0):(7798,364233),(2,1):(2271,110268),
    (3,0):(6976,321513),(3,1):(1938,92011),(3,2):(2593,124508),(3,5):(727,35589),
    (4,0):(9740,417022),(4,1):(2675,117237),(4,2):(2403,103241),(4,5):(770,35223),(4,9):(716,34537),
    (5,0):(8013,366344),(5,1):(3269,141728),(5,2):(2066,92338),(5,4):(2040,86471),(5,5):(990,42583),
    (5,9):(810,36059),(5,10):(592,26715),(5,17):(909,40982),(5,21):(409,18980),
    (6,None):(5142,246927),(7,None):(1425,69450),(8,None):(653,32594),(9,None):(251,14991)
}


def hydrate(search):
    for d in range(6,10):
        src=search/f"certificates/near-distance{d}.json.gz"
        dst=search/f"local-distance{d}"
        dst.mkdir(exist_ok=True)
        proof=dst/"certificate.json.gz"
        shutil.copyfile(src,proof)
        receipt=verify_archive(proof)
        (dst/"status.json").write_text(json.dumps(receipt)+"\n")
    # Latest checked archives make reconstruction cheap. A worker checkpoint
    # before the archive exists can independently regenerate the same proofs.
    ear_files=search/"certificates/ears"
    for raw in sorted(ear_files.glob("d*-m*.json.gz")):
        receipt=verify_archive(raw)
        name=f"d{receipt['distance']}-m{receipt['ear_mask']}"
        if raw.name!=name+".json.gz":raise ValueError("mislabeled ear certificate: "+raw.name)
        dst=search/"ear-census"/name
        dst.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(raw,dst/"certificate.json.gz")
        (dst/"status.json").write_text(json.dumps(receipt)+"\n")
    archives=sorted(ear_files.glob("ears-distance*-part*.tar.gz"))
    if not archives:return
    expected={(d,m) for d in range(2,6) for m in range(2**d) if not m&(m*2)}
    loaded=set()
    for archive in archives:
        with tarfile.open(archive,"r:gz") as tar:
            for d,m in sorted(expected-loaded):
                name=f"d{d}-m{m}"
                names=tar.getnames()
                if name+".json.gz" not in names:continue
                raw=tar.extractfile(name+".json.gz").read()
                receipt=json.loads(tar.extractfile(name+"-audit.json").read())
                if hashlib.sha256(gzip.decompress(raw)).hexdigest()!=receipt["sha256"]:raise ValueError(name)
                dst=search/"ear-census"/name
                dst.mkdir(parents=True,exist_ok=True)
                (dst/"certificate.json.gz").write_bytes(raw)
                (dst/"status.json").write_text(json.dumps(receipt)+"\n")
                loaded.add((d,m))


def prepare(worker,canonical,out):
    search=worker/"search"
    out.mkdir(parents=True,exist_ok=True)
    hydrate(search)
    binary=search/"marked_embedding.so"
    subprocess.run(["g++","-O3","-std=c++20","-shared","-fPIC",str(search/"marked_embedding.cpp"),"-o",str(binary)],check=True)
    subprocess.run([sys.executable,str(search/"ear_census.py"),str(search/"ear-census")],check=True)
    subprocess.run([sys.executable,str(search/"saturation_census.py"),str(search),str(search/"sat-census")],check=True)
    profile=json.loads((search/"sat-census/manifest.json").read_bytes())
    if {(r["distance"],r["ear_mask"]):(r["rows"],r["source_bytes"]) for r in profile}!=EXPECTED:
        raise ValueError("the independently archived full profile changed")
    worst=next(r for r in profile if (r["distance"],r["ear_mask"])==(4,0))
    if worst["source_sha256"]!="4bfe40c2e1004702daf734ee02969b44e2c0d70b3c4adf52b9e5928c17748f67":
        raise ValueError("the earlier hash-checked worst case changed")
    files=out/"files"
    subprocess.run([sys.executable,str(search/"reduction_packet.py"),str(worker/"lean"),str(files)],check=True)
    generated=build(worker/"lean",search/"sat-census",files)
    primary=[f"reductions/{REDUCTION}.lean",f"proofs/{REDUCTION}.H4.lean"]
    for path in primary:
        a=(files/path).read_bytes()
        if a!=(worker/"packet"/path).read_bytes():raise ValueError("registered parent packet mismatch: "+path)
    for path in [*primary,*[r["path"] for r in generated]]:
        archived=worker/"packet"/path
        if archived.is_file() and archived.read_bytes()!=(files/path).read_bytes():
            raise ValueError("the independently materialized Lean candidate differs: "+path)
        target=canonical/path
        if target.exists():raise ValueError("candidate overlaps existing canonical source: "+path)
        target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(files/path,target)
    lints=out/"lint"
    lints.mkdir(exist_ok=True)
    for path in [*primary,*[r["path"] for r in generated]]:
        status=subprocess.run([sys.executable,"-I","tools/lint.py",path,"data/catalog.json"],
                              cwd=canonical,text=True,capture_output=True)
        (lints/(Path(path).name+".json")).write_text(status.stdout)
        if status.returncode or not json.loads(status.stdout)["ok"]:raise ValueError(status.stdout+status.stderr)
    def unique(**conditions):
        vals=[r["path"] for r in generated if all(r.get(k)==v for k,v in conditions.items())]
        if len(vals)!=1:raise ValueError(str(conditions))
        return vals[0]
    pilot=[unique(role="exterior neighbors on a shortest path",distance=2),
           unique(role="positive graph certificate",distance=5,pattern=21),
           unique(role="direct certificate",distance=9)]
    weights={r["path"]:EXPECTED[(r["distance"],r.get("pattern"))][0] if r["role"] in ("positive graph certificate","direct certificate") else 1 for r in generated}
    groups=[[] for _ in range(4)]
    for name in sorted((r["path"] for r in generated if r["path"] not in pilot),key=weights.__getitem__,reverse=True):
        min(groups,key=lambda g:sum(weights[x] for x in g)).append(name)
    for name,paths in [("pilot",pilot),*[(f"group{i}",g) for i,g in enumerate(groups)]]:
        (out/(name+".txt")).write_text("\n".join(paths)+"\n")
    assert set(pilot).union(*map(set,groups))=={r["path"] for r in generated}
    (out/"case-manifest.json").write_text(json.dumps(profile,indent=2)+"\n")
    (out/"packet-manifest.json").write_text(json.dumps(generated,indent=2)+"\n")
    (out/"sha256.txt").write_text("".join(hashlib.sha256(p.read_bytes()).hexdigest()+"  "+str(p.relative_to(files))+"\n" for p in sorted(files.rglob("*.lean"))))
    print("Prepared",len(generated)+len(primary),"files.",sum(r["rows"] for r in profile),"checked rows.",flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("worker",type=Path);p.add_argument("canonical",type=Path);p.add_argument("out",type=Path)
    a=p.parse_args();prepare(a.worker.resolve(),a.canonical.resolve(),a.out.resolve())
