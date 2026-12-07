"""Compare every frozen native mark with the independent physical host reconstruction."""
import argparse
import contextlib
import csv
import hashlib
import json
from pathlib import Path
import os
import runpy
import struct
import sys


def main():
    p=argparse.ArgumentParser()
    for name in ("verifier","input","signed","fixed","receipt","old_domain","old_marks","witness","out"):
        p.add_argument(name,type=Path)
    a=p.parse_args()
    if hashlib.sha256(a.old_domain.read_bytes()).hexdigest()!="1d691ddb670f3b013c3b93e325521356618cb10dbd1d65590210df6b94514055":
        raise ValueError("not the frozen numbered host catalogue")
    sys.argv=[str(v) for v in (a.verifier,a.input,a.signed,a.fixed,a.receipt)]
    with open(os.devnull,"w") as sink,contextlib.redirect_stdout(sink):
        previous=runpy.run_path(str(a.verifier),run_name="__main__")
    catalog=previous["catalog"];rep=previous["rep"];axes=[d for d in range(1,2187) if rep[d]==d]
    planes=list(struct.iter_unpack("<13H",a.old_domain.read_bytes()));seen=set();kept=set();lost=[]
    with a.old_marks.open() as file:
        for row in csv.DictReader(file,delimiter="\t"):
            g,h,q=(int(row[k]) for k in ("group","host","quad"))
            geometry=tuple(axes[i] for i in planes[h]);marks=frozenset(x for i,x in enumerate(geometry) if (q>>i)&1)
            seen.add((h,q))
            if marks in catalog.get(frozenset(geometry),set()):kept.add((h,q))
            else:lost.append([g,h,q])
    catalog_count=sum(map(len,catalog.values()))
    assert len(kept)==catalog_count and len(seen)==10476
    selection=set(map(tuple,json.loads(a.witness.read_text())["group_marking"].values()))
    pair={(15763,808),(51691,106)}
    marks=dict(old_markings=len(seen),independently_reconstructed_markings=catalog_count,
        dropped_group_rows=sorted(lost),surviving_positive_27=selection<=kept,surviving_pair_AB=pair<=kept,
        signed_input_sha256=hashlib.sha256(a.input.read_bytes()).hexdigest(),
        source_geometry_sha256=hashlib.sha256(a.old_domain.read_bytes()).hexdigest())
    a.out.write_text(json.dumps(marks,indent=2)+"\n")
    print(len(kept),len(lost),marks["surviving_positive_27"],marks["surviving_pair_AB"])


if __name__=="__main__":main()
