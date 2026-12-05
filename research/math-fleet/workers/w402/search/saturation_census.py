"""Replay the 20 matching representatives and the four direct distance cases."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import time

from oriented_ears import reflect
from saturated_local import generate


def digest(path):
    with gzip.open(path,"rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()


def census(search,dest):
    dest.mkdir(parents=True,exist_ok=True)
    seedcases=json.loads((search/"ear-census/manifest.json").read_bytes())
    if len(seedcases)!=29:raise ValueError("the independent 29-case census is incomplete")
    queue=[]
    for case in seedcases:
        d,m=case["distance"],case["ear_mask"]
        if m<=reflect(d,m):
            queue.append((d,m,Path(case["certificate"]),case["certificate_sha256"]))
    for d in (6,7,8,9):
        original=search/f"local-distance{d}"
        queue.append((d,None,original/"certificate.json.gz",json.loads((original/"status.json").read_bytes())["sha256"]))
    if len(queue)!=24:raise ValueError("the symmetry quotient must leave 20 seeded and four direct cases")
    queue.sort(key=lambda q:(-q[0],q[1] or 0))
    records=[]
    for d,m,original,expected in queue:
        stem=f"distance{d}" if m is None else f"distance{d}-mask{m}"
        receipt=dest/(stem+".json")
        lean=dest/(stem+".lean.gz")
        verified=False
        if receipt.is_file() and lean.is_file():
            r=json.loads(receipt.read_bytes())
            verified=r["input_sha256"]==expected and digest(lean)==r["source_sha256"]
        if not verified:
            while True:
                try:
                    r=generate(original,lean)
                    break
                except OSError as error:
                    if error.errno!=28:raise
                    time.sleep(10)
            if r["input_sha256"]!=expected:raise ValueError(f"{stem} changed")
            receipt.write_text(json.dumps(r,indent=2,sort_keys=True)+"\n")
        records.append({"distance":d,"ear_mask":m,"rows":r["recovered"]["rows"],
                        "source_bytes":r["source_bytes"],"source_sha256":r["source_sha256"],
                        "input_sha256":expected,"source":lean.name,"audit":receipt.name})
        staged=dest/"manifest.tmp"
        staged.write_text(json.dumps(records,indent=2)+"\n")
        staged.replace(dest/"manifest.json")
        print(stem,r["recovered"]["rows"],r["source_bytes"],flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("search",type=Path)
    p.add_argument("destination",type=Path)
    a=p.parse_args()
    census(a.search,a.destination)
