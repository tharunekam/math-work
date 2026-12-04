"""Bounded complete fixtures for the label-first/second path refinements."""
import argparse
from collections import Counter
import hashlib
import json
from math import isqrt
from pathlib import Path
import time
from label_path_potential import LabelModel
from quantized_cutoff_exact import round_cutoff
from rank_cutoff_experiment import Bits
from sharp_model_base import LimitReached

BASE=Path(__file__).resolve().parent


def sha(b):
    return hashlib.sha256(b).hexdigest()


def new(mode,arith,level):
    return LabelModel(mode,arith,2**21,7,16,8,mode=="high",True,mersenne_odd_tail=True,
                      mersenne_window=True,reserved_none=mode=="high",residue_modulus=1155,
                      label_steps=level)


def case_run(mode,arith,level,X0,N0,node_cap,seconds,tag):
    started=time.monotonic()
    model=new(mode,arith,level)
    rows=[]
    trace=hashlib.sha256()
    maxdepth=0
    def search(X,N,d):
        nonlocal maxdepth
        if len(rows)>=node_cap or time.monotonic()-started>seconds:
            raise LimitReached("node/time cap")
        params=model.params(X)
        U,V=model.cutoff(X,params,N)
        S,Z,O,_=params
        known={p for p in X if N<=p}
        kids=[p for p in model.range_candidates(X,O,S,N,U) if not model.skip(p,known,S,Z)]
        rows.append((X,N,U,kids))
        trace.update((json.dumps([X,N,U,V,kids],separators=(",",":"))+"\n").encode())
        maxdepth=max(d,maxdepth)
        for p in kids:
            search([p]+X,p+1,d+1)
    try:
        search(X0,N0,0)
        status="complete_unverified"
    except LimitReached as e:
        status=str(e)
    search_seconds=time.monotonic()-started
    result={"status":status,"steps":level,"nodes":len(rows),"search_seconds_including_cold_cache":search_seconds,
            "trace_sha256":trace.hexdigest(),"max_depth":maxdepth,"sharp_tests_search":model.tested,
            "candidate_operations_search":model.candidates,"cache_entries_by_level_search":[len(c) for c in model.label_cache],
            "label_search_stats":dict(model.label_stats),"verified_lean":False}
    if status!="complete_unverified":
        return result
    if sum(len(k) for _,_,_,k in rows)!=len(rows)-1:
        raise ValueError("not a complete preorder tree")
    pstart=time.monotonic()
    bits=Bits()
    fallback=0
    expbits=0
    deg=Counter()
    for X,N,U,kids in rows:
        params=model.params(X)
        S,Z,O,_=params
        known={p for p in X if N<=p}
        k=len(kids)
        deg[k]+=1
        explicit=None
        if not(k==0 and N>=5 and model.sharp(X,params,N,16*N)):
            h=max(5,N)
            while not model.rough(params,h):
                h*=2
            H=round_cutoff(N,h,8)
            assert U<=H
            broad=[p for p in model.range_candidates(X,O,S,N,H) if not model.skip(p,known,S,Z)]
            assert broad[:k]==kids
            next_u=broad[k] if k<len(broad) else H
            assert U<=next_u
            if not model.sharp(X,params,next_u,16*next_u):
                shift=max(0,(U-N).bit_length()-8)
                mantissa=(U-N)>>shift
                assert U-N==mantissa<<shift and shift<64
                explicit=mantissa,shift
                fallback+=1
                assert model.sharp(X,params,U,16*U)
        bits.emit(k,explicit)
        expbits+=1 if N==U else 15
    bp=BASE/"label_payloads"/f"{tag}-step{level}.bin"
    bp.parent.mkdir(exist_ok=True)
    if bp.exists():
        assert bp.read_bytes()==bits.data
    else:
        bp.write_bytes(bits.data)
    result.update(rank_bits=bits.n,rank_bytes=len(bits.data),rank_fallbacks=fallback,
                  rank_encoding_seconds=time.monotonic()-pstart,rank_payload=str(bp.relative_to(BASE)),
                  rank_sha256=sha(bits.data),fixed_field_bits=expbits,degree_histogram=dict(deg))
    return result


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--cases",choices=("small","large"),required=True)
    ap.add_argument("--steps",type=int,choices=(0,1,2),required=True)
    ap.add_argument("--max-seconds-per-case",type=int,default=50)
    a=ap.parse_args()
    arith=(BASE/"SevenArith.snapshot.lean").read_text()
    cmp=json.loads((BASE/"residue_potential_comparison.json").read_text())
    inputs=[{"mode":r["mode"],"id":r["old_id"],"X":r["X"],"N":r["N"],
             "frozen_expected":r["runs"][-1]["nodes"]} for r in cmp["cases"]]
    if a.cases=="large":
        cp=json.loads((BASE/"runs_v9/high_1155_100k/checkpoint.json").read_text())
        rr={}
        for ch in cp["sealed_chunks"]:
            p=BASE/"runs_v9/high_1155_100k/chunks"/ch["file"]
            buf=p.read_bytes()
            assert sha(buf)==ch["sha256"]
            for ln in buf.splitlines():
                rec=json.loads(ln)
                if rec["id"]<=38396:
                    rr[rec["id"]]=rec
        assert cp["entered_nodes"]==100000
        rr.update({f["id"]:f for f in cp["frames"]})
        record=rr[38396]
        assert record["subtree_nodes"]==13976
        X=[]
        z=record
        while z["parent"] is not None:
            X.append(z["incoming_prime"]);z=rr[z["parent"]]
        inputs=[{"mode":"high","id":38396,"X":X+[23,137,547],"N":record["N"],
                 "frozen_expected":record["subtree_nodes"]}]
    out=BASE/f"label_{a.cases}_step{a.steps}.json"
    assert not out.exists()
    res={"scope":"Complete numerical fixtures when indicated; not an accepted checker or complete High root",
         "steps":a.steps,"case_set":a.cases,"lean_verified":False,
         "sources":{n:sha((BASE/n).read_bytes()) for n in (
             "label_subtree_benchmark.py","label_path_potential.py","durable_sharp_v9_residue.py",
             "quantized_cutoff_exact.py","rank_cutoff_experiment.py","sharp_model_base.py",
             "SevenArith.snapshot.lean","residue1155_integer_certificate.json",
             "residue_potential_comparison.json","v9_100000.manifest.json")},"cases":[]}
    for i,c in enumerate(inputs):
        tag=f"{a.cases}-{c['mode']}-{c['id']}"
        rr=case_run(c["mode"],arith,a.steps,c["X"],c["N"],18000,a.max_seconds_per_case,tag)
        if a.steps==0 and rr["status"]=="complete_unverified":
            assert rr["nodes"]==c["frozen_expected"]
        res["cases"].append(dict(**c,run=rr))
        out.write_text(json.dumps(res,indent=2)+"\n")
        print(json.dumps({k:rr.get(k) for k in ("status","steps","nodes","rank_bits",
              "search_seconds_including_cold_cache","rank_encoding_seconds")}),flush=True)


if __name__=="__main__":
    main()
