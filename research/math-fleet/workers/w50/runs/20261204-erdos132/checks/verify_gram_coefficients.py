"""Replay a whole published palette as identities of multivariate polynomials.

Build the private extension with the C++17 toolchain and the headers for the
Python interpreter in use, for example:

  c++ -std=c++17 -O3 -shared -fPIC $(python3-config --includes) \
      gram_coefficients.cpp -lgmpxx -lgmp -o _gramcoeff.so

The input is decoded as JSON, then every labelled cofactor is expanded over
the integers. A zero residual proves coefficient-by-coefficient equality for
this independent replay. Kernel proofs have a separate receipt.
"""
import argparse
import collections
import gzip
import hashlib
import json
from pathlib import Path
import sys
import time

import _gramcoeff

def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("bank",type=Path)
    p.add_argument("sites",type=int)
    p.add_argument("colours",type=int)
    p.add_argument("expected",type=int)
    p.add_argument("bank_sha256")
    p.add_argument("directory",type=Path)
    p.add_argument("--reuse",type=Path,help="Reuse full previously checked intervals after comparing original bytes and checker hashes")
    a=p.parse_args()
    if sha(a.bank)!=a.bank_sha256:
        raise ValueError("Input bank SHA-256 differs")
    a.directory.mkdir(parents=True,exist_ok=True)
    here=Path(__file__).resolve().parent
    meta={"bank_sha256":a.bank_sha256,"sites":a.sites,"colours":a.colours,
          "driver_sha256":sha(Path(__file__)),"source_sha256":sha(here/"gram_coefficients.cpp")}
    total=0; histogram=collections.Counter(); interval=10000
    selected=hashlib.sha256(); start=time.monotonic(); intervals=[]
    hist=collections.Counter(); subset=hashlib.sha256(); first=0
    ready={}
    if a.reuse is not None:
        for path in sorted(a.reuse.glob("??????-??????.json")):
            saved=json.loads(path.read_text())
            first_saved=saved["first"]; last_saved=saved["end_exclusive"]
            inputs=saved["inputs"]
            if (last_saved-first_saved!=interval or first_saved%interval or
                    first_saved<0 or last_saved>a.expected or
                    any(inputs[key]!=meta[key] for key in ("sites","colours","bank_sha256","source_sha256")) or
                    sum(saved["degree_counts"].values())!=interval):
                raise ValueError("Invalid reusable interval "+str(path))
            ready[first_saved]=saved
    def flush():
        nonlocal hist,subset,first
        if first in ready:
            saved=ready[first]
            if saved["end_exclusive"]!=total or saved["selected_sha256"]!=subset.hexdigest():
                raise ValueError("Previously checked interval has different source bytes")
            hist=collections.Counter({int(k):v for k,v in saved["degree_counts"].items()})
            histogram.update(hist)
        record={"first":first,"end_exclusive":total,"selected_sha256":subset.hexdigest(),
                "degree_counts":dict(sorted(hist.items()))}
        out=a.directory/f"{first:06d}-{total:06d}.json"
        nextfile=out.with_suffix(".tmp")
        nextfile.write_text(json.dumps({"inputs":meta,**record},indent=2)+"\n")
        nextfile.replace(out)
        intervals.append(record)
        print(f"{total} of {a.expected} identities, {time.monotonic()-start:.3f}s",flush=True)
        first=total;hist=collections.Counter();subset=hashlib.sha256()
    opener=gzip.open if a.bank.suffix==".gz" else open
    with opener(a.bank,"rb") as stream:
        for line_num,line in enumerate(stream,1):
            row=json.loads(line)
            if row["n"]!=a.sites or max(row["pattern"])+1!=a.colours:
                continue
            if first not in ready:
                try:
                    degree=_gramcoeff.check(row,a.sites,a.colours)
                except Exception as e:
                    raise ValueError(f"Rejected selected row {total} on source line {line_num}") from e
                hist[degree]+=1;histogram[degree]+=1
            total+=1
            subset.update(line);selected.update(line)
            if total-first==interval:
                flush()
    if total!=a.expected:
        raise ValueError(f"Checked {total} identities, expected {a.expected}")
    if total>first:
        flush()
    receipt={"result":"PASS_ALL_SYMBOLIC_COEFFICIENTS","inputs":meta,"rows":total,
             "selected_lines_sha256":selected.hexdigest(),"degree_counts":dict(sorted(histogram.items())),
             "elapsed_seconds":round(time.monotonic()-start,3),"intervals":intervals,
             "verification":"Complete checked signed integer coefficient expansion; independent computational replay",
             "reused_intervals":sorted(ready),"lean_kernel_receipt":False}
    out=a.directory/"complete.json"
    out.write_text(json.dumps(receipt,indent=2)+"\n")
    print(f"complete: {out}",flush=True)

if __name__=="__main__":
    main()
