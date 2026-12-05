"""Map each original physical proof's authenticated source bytes to its disjoint numerical leaves."""
import argparse
import base64
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import tarfile

import read_replacement_lanes as regional


def index(region, repo):
    commit = regional.C00_PACKAGE if region == 0 else regional.HEAD
    directory = regional.SOURCE + f"C{region:02}"
    packed = subprocess.check_output(["git","-C",str(repo),"archive",commit,"--",directory],timeout=300)
    with tarfile.open(fileobj=io.BytesIO(packed),mode="r:") as bundle:
        manifest = json.load(bundle.extractfile(directory+"/manifest.json"))
        chunks=[]
        for k,part in enumerate(manifest["parts"]):
            assert part["path"]==f"sources-{k:02}.xz.b64"
            source=base64.b64decode(bundle.extractfile(directory+"/"+part["path"]).read().strip(),validate=True)
            assert len(source)==part["bytes"] and hashlib.sha256(source).hexdigest()==part["sha256"]
            chunks.append(source)
    raw=b"".join(chunks)
    assert manifest["region"]==region and hashlib.sha256(raw).hexdigest()==manifest["sha256"]==regional.PIN[region]
    cases={r["file"] for r in manifest["physical_cases"]}
    counts={}
    seen=set()
    file_hashes={}
    prefix=rb"^namespace W113Vega13\.C%02d\.N(\d+)$"%region
    with tarfile.open(fileobj=io.BytesIO(raw),mode="r|xz") as z:
        for f in z:
            assert f.isfile() and f.name not in file_hashes
            source=z.extractfile(f).read()
            sha=hashlib.sha256(source).hexdigest()
            assert sha==manifest["files"][f.name]
            file_hashes[f.name]=sha
            if f.name not in cases or not f.name.startswith("proofs/"):continue
            nodes=[int(n) for n in re.findall(prefix,source,re.M)]
            assert nodes and len(nodes)==len(set(nodes)) and not seen.intersection(nodes)
            counts[sha]={"path":f.name,"leaf_nodes":nodes}
            seen.update(nodes)
    assert file_hashes==manifest["files"] and len(seen)=={0:9428,4:2000,8:3134}[region]
    return {"region":region,"source_commit":commit,"physical_archive_sha256":regional.PIN[region],
            "distinct_raw_source_leaves":len(seen),"proof_files":len(counts),"sources":counts}


def accepted(source_indexes, receipts):
    indexes={r["region"]:r for r in source_indexes}
    complete={}
    for n,index in indexes.items():
        if n==4:
            complete_path=receipts/"C04-official-complete.json"
            proof=json.loads(complete_path.read_bytes())
            assert proof["registered_source_archive_sha256"]==index["physical_archive_sha256"]
            assert proof["all_original_verdicts_accepted"] and proof["all_source_bytes_rehashed"] and proof["all_exit_codes_zero"]
            assert proof["accepted_proofs"]==len(index["sources"])==55 and proof["accepted_original_obligations"]==82
            complete[n]={"verified_official_proof_files":55,"verified_disjoint_leaves":index["distinct_raw_source_leaves"],
                         "total":index["distinct_raw_source_leaves"],"complete_official_receipt_sha256":hashlib.sha256(complete_path.read_bytes()).hexdigest()}
            continue
        proofs={}
        for f in sorted(receipts.glob(f"C{n:02}-lane*.json")):
            record=json.loads(f.read_bytes())
            assert record["region"]==n and record["original_archive_sha256"]==index["physical_archive_sha256"]
            for d in record["decisions"]:
                if d["decision"]!="accepted" or not d["path"].startswith("proofs/"):continue
                src=index["sources"][d["source_sha256"]]
                assert src["path"]==d["path"] and d["exit"]==0 and d["source_sha256"] not in proofs
                proofs[d["source_sha256"]]={"file":src["path"],"verdict_sha256":d["verdict_sha256"],
                                            "original_zip_id":record["artifact"]["id"],
                                            "leaf_count":len(src["leaf_nodes"])}
        complete[n]={"verified_official_proof_files":len(proofs),"verified_disjoint_leaves":
                     sum(x["leaf_count"] for x in proofs.values()),"total":index["distinct_raw_source_leaves"],
                     "individual_sources":proofs}
    return complete

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo",type=Path);parser.add_argument("output",type=Path)
    parser.add_argument("receipts",type=Path);parser.add_argument("--regions",nargs="+",type=int,choices=(0,4,8),default=(0,8))
    a=parser.parse_args();a.output.mkdir(parents=True,exist_ok=True)
    indices=[]
    for n in a.regions:
        dataset=index(n,a.repo);indices.append(dataset)
        (a.output/f"C{n:02}-source-leaves.json").write_text(json.dumps(dataset,sort_keys=True,separators=(",",":"))+"\n")
    verdict=accepted(indices,a.receipts)
    (a.output/"accepted-leaf-coverage.json").write_text(json.dumps(verdict,sort_keys=True,separators=(",",":"))+"\n")
    print({n:{k:v for k,v in r.items() if k!="individual_sources"} for n,r in verdict.items()})
