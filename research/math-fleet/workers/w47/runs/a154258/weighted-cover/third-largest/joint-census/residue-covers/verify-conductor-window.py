"""Reconstruct every included bounded witness for a conductor weight and replay its checks."""
from argparse import ArgumentParser
from collections import defaultdict
from importlib.util import module_from_spec, spec_from_file_location
from math import gcd
from pathlib import Path
import json
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.set_int_max_str_digits(0)

def load(name,file):
    spec=spec_from_file_location(name,HERE/file)
    module=module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def grid(parity,smax,tmax):
    f=[0,1]
    for i in range(2,max(smax,tmax)+1):
        f.append(f[-2]+f[-1])
    points={}
    for s in range(2,smax+1):
        for t in range(2,tmax+1):
            odds=f[s]%2+f[t]%2
            if odds and odds%2!=parity:
                points.setdefault(f[s]+f[t]**2,(s,t))
    return list(points.items())

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("receipt",type=Path)
    p.add_argument("unit_checker",type=Path)
    p.add_argument("cover_checker",type=Path)
    p.add_argument("--part",choices=("both","units","covers"),default="both")
    p.add_argument("--shards",type=int,default=1)
    p.add_argument("--shard",type=int,default=0)
    args=p.parse_args()
    assert 0<=args.shard<args.shards
    witness=load("window_list_construction","make-weight9-window110.py")
    base=load("conductor_census","conductor-wildcards.py")
    cover=load("conductor_cover","wildcard-cover.py")
    receipt=json.loads(args.receipt.read_text())
    rank=receipt["weight"]
    cases,joint=base.factor_small(rank,json.loads((HERE/"trial-hints.json").read_text()))
    assert len(cases)==receipt["maximal_conductors"] and joint.bit_length()==receipt["joint_cofactor_bits"]
    rows=receipt["cases"]
    names={(r["parity"],r["M"]) for r in rows}
    all_cells={(p,int(m)) for p in (0,1) for m in cases}
    assert len(names)==len(rows) and names<=all_cells
    if receipt["status"]=="COMPLETE":
        assert names==all_cells
    else:
        assert receipt["status"]=="PARTIAL"
    refined={}
    if "quota_certificate" in receipt:
        quota=load("window_period_quotas","verify-period-quotas.py")
        file=args.receipt.parent/receipt["quota_certificate"]
        refined_receipt=json.loads(file.read_text())
        assert refined_receipt["weight"]==rank
        refined=quota.verify(refined_receipt,cases,base)
    grouped=defaultdict(list)
    for row in rows:
        assert row["feasible"] is False
        case=cases[str(row["M"])]
        assert 0<=row["wildcards"]<=case["quota"] and row["primes"]==len(case["ps"])
        if row["wildcards"]<case["quota"]:
            assert row["M"] in refined and refined[row["M"]]<=row["wildcards"]
        scope=row["scope"]
        assert scope in ("global","individual")
        grouped[(row["grid"],row["parity"],row["M"] if scope=="individual" else 0)].append(row)
    for group_number,((grid_name,parity,m),users) in enumerate(sorted(grouped.items())):
        if group_number%args.shards!=args.shard:
            continue
        shape=receipt["grids"][grid_name]
        items=grid(parity,shape["smax"],shape["tmax"])
        modulus=int(cases[str(m)]["rem"]) if m else joint
        divisor=gcd(modulus,int(shape["collision_divisors"][parity]))
        points=witness.choose(items,divisor,parity,bool(m))
        assert all(len(points)==r["samples"] for r in users)
        if args.part in ("both","units"):
            text=f"{modulus} {parity} {len(points)}\n"+"".join(f"{s} {t}\n" for s,t in points)
            result=subprocess.run([args.unit_checker],input=text,text=True,capture_output=True,check=True)
            print("units",grid_name,parity,m,result.stdout.strip(),flush=True)
        if args.part in ("both","covers"):
            vals=[base.fibonacci_pair(s)[0]+base.fibonacci_pair(t)[0]**2 for s,t in points]
            assert len(set(vals))==len(points)
            for row in users:
                case=cases[str(row["M"])]
                columns=[]
                for p in case["ps"]:
                    residues=[v%p for v in vals]
                    ids={x:i for i,x in enumerate(sorted(set(residues)))}
                    columns.append([ids[x] for x in residues])
                verdict=cover.run(args.cover_checker,len(vals),row["wildcards"],columns)
                assert verdict["feasible"] is False
                print("excluded",parity,row["M"],len(vals),verdict["nodes"],verdict["cuts"],flush=True)
    print("complete",receipt["status"],len(rows),args.part,args.shard,args.shards,flush=True)

if __name__=="__main__":
    main()
