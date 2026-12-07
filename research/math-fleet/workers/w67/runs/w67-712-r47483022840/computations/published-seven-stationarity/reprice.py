"""Reprice a fixed seven-vertex flag certificate along its zero-expectation direction."""
import argparse
import copy
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

from slope_oracle import slope_oracle

PIN = "28b83b6f215cb886d2abdc89b33fdae3f17a7e3f"
SHA = "36f31cb3e30fa353c83a4a23b20cfed5846594d9983cd4f881ec7cf4cdc18625"
N = 179920412317534044
D = 322560000000000000
COUNT = 13_051_375

def minimum(rows):
    def value(delta):
        return max(n+s*delta for s,n,*_ in rows)
    if not min(x[0] for x in rows)<0<max(x[0] for x in rows):
        raise ValueError("expected both slope signs")
    left,right=-1,1
    while value(left)<=value(left+1):
        left*=2
    while value(right)>value(right+1):
        right*=2
    while left<right:
        mid=(left+right)//2
        if value(mid)>value(mid+1):
            left=mid+1
        else:
            right=mid
    n=value(left)
    if n>min(value(0),value(left+1),value(left-1)):
        raise ValueError("invalid minimax location")
    return left,n

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository",type=Path)
    parser.add_argument("out",type=Path)
    parser.add_argument("--threads",type=int,default=2)
    args=parser.parse_args()
    root=args.repository.resolve()
    if subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()!=PIN:
        raise ValueError("published source revision mismatch")
    raw=(root/"certificate/K4_turan_order7_certificate.json").read_bytes()
    if hashlib.sha256(raw).hexdigest()!=SHA:
        raise ValueError("published certificate digest mismatch")
    cert=json.loads(raw)
    out=args.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    sys.path.insert(0,str(root/"search"))
    import exactify_five_root as author
    baseline=out/"baseline"
    baseline.mkdir(exist_ok=True)
    original=author.generate_verifier
    try:
        author.generate_verifier=lambda: slope_oracle(original())
        before=author.verify(cert,baseline,args.threads)
    finally:
        author.generate_verifier=original
    if (before["numerator"],before["denominator"],before["raw_count"])!=(N,D,COUNT):
        raise ValueError("baseline does not reproduce published scan")
    rows=[list(map(int,l.split())) for l in (baseline/"exact_result.txt.slopes").read_text().splitlines()]
    if sum(x[3] for x in rows)!=COUNT or max(x[1] for x in rows)!=N:
        raise ValueError("incomplete slope partition")
    reference=json.loads(Path(__file__).with_name('reference-slopes.json').read_text())
    raw_histogram={row['slope']:row['raw'] for row in reference['rows']}
    if {s:count for s,_,_,count,_ in rows} != raw_histogram:
        raise ValueError('independent complete seven-vertex slope distribution differs')
    delta,n=minimum(rows)
    active=[(s,m) for s,y,m,*_ in rows if y+s*delta==n]
    tau=cert["stationarity"]["tau_numerator"]
    receipt=dict(source="taeyool/tetrahedron-turan",external_revision=PIN,certificate_sha256=SHA,
        original_numerator=N,denominator=D,raw_count=COUNT,slope_classes=len(rows),
        original_tau=tau,integer_delta=delta,adjusted_tau=tau+delta,adjusted_numerator=n,
        adjusted_bound=str(Fraction(n,D)),active=active,strict_improvement=n<N,
        independent_reprice_complete=False,worker_commit=os.environ.get("GITHUB_SHA"))
    def save(name,value):
        (out/name).write_text(json.dumps(value,indent=2)+"\n")
    save("baseline-result.json",before)
    save("slope-rows.json",rows)
    save("result.json",receipt)
    adjusted=copy.deepcopy(cert)
    adjusted["stationarity"]["tau_numerator"]=tau+delta
    fresh=out/"adjusted"
    fresh.mkdir(exist_ok=True)
    after=author.verify(adjusted,fresh,args.threads,extra_masks=[m for s,m in active][:40],
                        cross_check_pricing=True)
    if (after["numerator"],after["denominator"],after["raw_count"])!=(n,D,COUNT):
        raise ValueError("independent exhaustive reprice disagreed")
    receipt["independent_reprice_complete"]=True
    save("adjusted-result.json",after)
    save("result.json",receipt)
    print(json.dumps(receipt,indent=2))
if __name__=="__main__":
    main()
