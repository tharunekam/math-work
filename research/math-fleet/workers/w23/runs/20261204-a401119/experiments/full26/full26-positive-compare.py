#!/usr/bin/env python3
"""Pair independently computed exact spectra; check all four-point witnesses again."""
from pathlib import Path
import hashlib, json, runpy, sys
root=Path(__file__).resolve().parent
ref=runpy.run_path(str(root/"full26-verify.py"))
N=1<<26
def check(ok,msg):
    if not ok: raise ValueError(msg)
def read(path,mode,indices,known):
    raw=path.read_bytes(); meta={}; rows={}; fields=None
    for line in raw.decode("ascii").splitlines():
        if line.startswith("# "):
            k,v=line[2:].split("\t",1);check(k not in meta,"duplicate metadata");meta[k]=v
        elif line.startswith("index\t"):
            check(fields is None,"duplicate header");fields=line.split("\t")
        else:
            check(fields is not None,"missing header");vs=line.split("\t");check(len(vs)==len(fields),"invalid row");r=dict(zip(fields,vs))
            i=int(r["index"]);check(i not in rows,"duplicate index")
            rows[i]=r
    check(meta["schema"]=="A401119-positive26-v1" and meta["mode"]==mode,"bad method")
    p=int(meta["poly_decimal"]);ref["check_field"](p)
    check(int(meta["generator"])==2,"bad generator")
    check(list(rows)==indices and int(meta["processed"])==int(meta["scheduled"])==len(indices) and int(meta["unprocessed"])==0,"incomplete or out-of-order rows")
    certificates={}
    for i,r in rows.items():
        d=int(r["exponent"]);check(d==known[i],"representative mismatch")
        pairs,outs,mx,w0,w2,w4,other,b,x,y=(int(r[k]) for k in ("pairs","output_count","max_pairs","omega0","omega2","omega4","other_outputs","four_output","pair_x","pair_y"))
        hist={}
        for s in r["full_pair_histogram"].split(","):
            k,v=map(int,s.split(":"));check(k>=0 and v>0 and k not in hist,"bad histogram");hist[k]=v
        check(sum(hist.values())==outs==N and sum(k*v for k,v in hist.items())==pairs==N//2,"bad totals")
        check(max(hist)==mx and (hist.get(0,0),hist.get(1,0),hist.get(2,0))==(w0,w2,w4) and other==N-w0-w2-w4,"summary mismatch")
        # A result of global DU=4 needs both upper bound and an attained fiber.
        check(mx==2 and w4>0 and other==0,"observed result is not exact DU4")
        xs=(x,x^1,y,y^1);check(len(set(xs))==4 and min(xs)>=0 and max(xs)<N,"bad four-point witness")
        for z in (x,y):
            check(ref["power"](z,d,p)^ref["power"](z^1,d,p)==b,"independent witness replay failed")
        sr={"index":i,"exponent":d,"pair_histogram":hist,"delta":2*mx}
        digest=hashlib.sha256(json.dumps(sr,sort_keys=True,separators=(",",":")).encode()).hexdigest()
        certificates[i]={"spectrum":sr,"spectrum_sha256":digest,"four_point_witness":{"output":b,"inputs":xs}}
    return {"scope":meta["scope"],"field_polynomial":p,"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":ref["git_blob"](raw),"rows":certificates}
def main():
    if len(sys.argv)!=5: raise ValueError("usage: reps.tsv benchmark|all primary.tsv independent.tsv")
    raw=Path(sys.argv[1]).read_bytes();check(ref["git_blob"](raw)=="6e5af55fcf248296402959b722edee2902674b20","known source mismatch")
    known=[int(s.split("\t")[0]) for s in raw.decode("ascii").splitlines()]
    scope=sys.argv[2];check(scope in ("benchmark","all"),"bad scope");ids=[0,12,24] if scope=="benchmark" else list(range(25))
    a=read(Path(sys.argv[3]),"primary",ids,known);b=read(Path(sys.argv[4]),"independent",ids,known)
    check(a["scope"]==b["scope"]==scope and a["field_polynomial"]==67108935 and a["field_polynomial"]!=b["field_polynomial"],"field/scope mismatch")
    for i in ids:
        check(a["rows"][i]["spectrum"]==b["rows"][i]["spectrum"],"independent complete census mismatch")
    print(json.dumps({"schema_version":1,"target":"oeis-a401119","scope":scope,"dimension":26,"matched_actual_frobenius_representatives":len(ids),"verified_exact_DU4_exponents":[known[i] for i in ids],"pairs_per_exponent_per_method":N//2,"model_1":a,"model_2":b,"official_lean_checker":False,"note":"Two exhaustive finite computations agree. This is not an all-dimension theorem or Lean checker receipt."},sort_keys=True,indent=2))
if __name__=="__main__":main()
