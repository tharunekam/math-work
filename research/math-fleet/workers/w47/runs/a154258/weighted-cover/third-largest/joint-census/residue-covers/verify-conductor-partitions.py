"""Check complete residue partitions for every unknown-prime group on a finite grid."""
from argparse import ArgumentParser
from functools import lru_cache
from importlib.util import spec_from_file_location,module_from_spec
from math import gcd,lcm,prod
from pathlib import Path
import json
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.set_int_max_str_digits(0)

def load(name,file):
    spec=spec_from_file_location(name,HERE/file)
    m=module_from_spec(spec)
    spec.loader.exec_module(m)
    return m

def support_contains(part,representative):
    while part>1:
        g=gcd(part,representative)
        if g==1:
            return False
        part//=g
    return True

def check_units(exe,modulus,parity,points):
    if modulus==1:
        return
    text=f"{modulus} {parity} {len(points)}\n"+"".join(f"{s} {t}\n" for s,t in points)
    result=subprocess.run([exe],input=text,text=True,capture_output=True,check=True)
    print("unit-product",parity,modulus.bit_length(),result.stdout.strip(),flush=True)

def setup(receipt,quota_file,base,quota,window):
    census,_=base.factor_small(receipt["weight"],json.loads((HERE/"trial-hints.json").read_text()))
    qr=json.loads(quota_file.read_text())
    assert qr["weight"]==receipt["weight"]
    quota.verify(qr,census,base)
    remaining={}
    for key,r in qr["cases"].items():
        m=int(key)
        parts=quota.primitive_parts(m,int(census[key]["rem"]),base.fibonacci_pair)
        for i,(d,x) in zip(r["groups"],parts):
            meta=qr["groups"][i]
            assert d==meta["period"]
            for p in meta["factors"]:
                while x%p==0:
                    x//=p
            assert remaining.setdefault(i,x)==x
    groups={}
    certificates=receipt.get("prime_certificates",{})
    check_prime=load("basis_pocklington","check-pocklington.py").verifier(certificates)
    for r in receipt["groups"]:
        p,i=r["parity"],r["group"]
        assert p in (0,1) and (p,i) not in groups
        L=qr["groups"][i]["cutoff"]
        block_product=prod(int(b["part"]) for b in r["blocks"])
        assert remaining[i]%block_product==0
        free=int(r.get("free", remaining[i]//block_product))
        r={**r,"free":str(free)}
        assert free>=1 and r["wild"]==quota.product_bound(free,L+1)
        parts=[free]
        for block in r["blocks"]:
            h,a=int(block["part"]),int(block["display"])
            assert a>1 and h%a==0 and support_contains(h,a)
            if block["proof"]=="prime-by-lower-bound":
                assert a<(L+1)**2 and block["copies"]==1
            elif block["proof"]=="pocklington":
                assert block["copies"]==1 and check_prime(a)
            else:
                assert block["proof"]=="separated-distinct-residues"
                assert block["copies"]==quota.product_bound(h,L+1)
            assert all(gcd(h,w)==1 for w in parts)
            parts.append(h)
        assert prod(parts)==remaining[i]
        groups[p,i]=r
    grids={p:window.grid(p,receipt["smax"],receipt["tmax"]) for p in (0,1)}
    return qr,census,groups,grids

def main():
    cmd=ArgumentParser(description=__doc__)
    cmd.add_argument("basis",type=Path)
    cmd.add_argument("unit_checker",type=Path)
    cmd.add_argument("--covers",type=Path)
    cmd.add_argument("--cover-checker",type=Path)
    cmd.add_argument("--part",choices=("all","partitions","covers"),default="all")
    cmd.add_argument("--parity",type=int,choices=(0,1))
    args=cmd.parse_args()
    receipt=json.loads(args.basis.read_text())
    base=load("basis_conductor","conductor-wildcards.py")
    quota=load("basis_period_quotas","verify-period-quotas.py")
    window=load("basis_window","verify-conductor-window.py")
    run=load("basis_cover","wildcard-cover.py")
    qr,census,groups,grids=setup(receipt,args.basis.parent/receipt["base_quota"],base,quota,window)
    parities=(0,1) if args.parity is None else (args.parity,)
    if args.part in ("all","partitions"):
        for p in parities:
            grid=grids[p]
            free=lcm(*(int(r["free"]) for (parity,_),r in groups.items() if p==parity))
            check_units(args.unit_checker,free,p,[indices for _,indices in grid])
            displays={int(b["display"]) for (parity,_),r in groups.items() if p==parity
                      for b in r["blocks"] if b["proof"]=="separated-distinct-residues"}
            for a in sorted(displays):
                representatives={}
                for x,indices in grid:
                    representatives.setdefault(x%a,indices)
                check_units(args.unit_checker,a,p,list(representatives.values()))
    if args.covers is not None and args.part in ("all","covers"):
        assert args.cover_checker is not None
        results=json.loads(args.covers.read_text())
        rows=results["cases"]
        if results.get("status")=="COMPLETE_BY_UNION":
            earlier=json.loads((args.covers.parent/results["prior_manifest"]).read_text())
            assert earlier["weight"]==results["weight"]==receipt["weight"]
            prior={(r["parity"],r["M"]) for r in earlier["cases"] if r["feasible"] is False}
            new={(r["parity"],r["M"]) for r in rows if r["feasible"] is False}
            full={(p,int(m)) for m in census for p in (0,1)}
            assert len(prior)==len(earlier["cases"])==results["prior_count"]
            assert len(new)==len(rows)==results["new_count"] and not prior&new
            assert prior|new==full and len(full)==results["union_count"]
        assert len(rows)==len({(r["parity"],r["M"]) for r in rows})
        for r in rows:
            p,m=r["parity"],r["M"]
            if p not in parities:
                continue
            assert r["feasible"] is False
            moduli=list(census[str(m)]["ps"])
            wild=0
            for i in qr["cases"][str(m)]["groups"]:
                g=groups[p,i]
                wild+=g["wild"]
                moduli.extend(qr["groups"][i]["factors"])
                for b in g["blocks"]:
                    moduli.extend([int(b["display"])]*b["copies"])
            assert len(moduli)==r["column_count"] and wild==r["wildcards"]
            vals=[x for x,_ in grids[p]]
            assert len(vals)==r["samples"]
            tables=[]
            for a in moduli:
                residues=[v%a for v in vals]
                ids={x:j for j,x in enumerate(sorted(set(residues)))}
                tables.append([ids[x] for x in residues])
            parameters=[]
            if r.get("split_prefix") == [3,5]:
                assert moduli[:2] == [3,5]
                parameters=["--split-two"]
            elif "rounds" in r or "sparse_cap" in r:
                parameters=["--rounds",str(r["rounds"]),"--sparse-cap",str(r["sparse_cap"])]
            if parameters:
                replay=subprocess.run([str(args.cover_checker),*parameters],
                                      input=run.serialize(len(vals),wild,tables),
                                      text=True,capture_output=True,check=True)
                outcome=json.loads(replay.stdout)
            else:
                outcome=run.run(args.cover_checker,len(vals),wild,tables)
            assert outcome["feasible"] is False
            print("excluded",p,m,outcome["nodes"],outcome["cuts"],flush=True)
    print("complete",args.part,flush=True)

if __name__=="__main__":
    main()
