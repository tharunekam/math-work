"""Rebuild, check unit differences, and exhaust enlarged-window conductor submissions."""
from argparse import ArgumentParser
from importlib.util import spec_from_file_location,module_from_spec
import json
from math import prod
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.set_int_max_str_digits(0)


def load(name,filename):
    spec=spec_from_file_location(name,HERE/filename)
    module=module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def coordinates(p):
    fib=[0,1]
    for _ in range(2,321):
        fib.append(fib[-1]+fib[-2])
    seen=set()
    def append(smax,tmax):
        result=[]
        for s in range(2,smax+1):
            for t in range(2,tmax+1):
                odd=fib[s]%2+fib[t]%2
                x=fib[s]+fib[t]**2
                if odd and odd%2!=p and x not in seen:
                    seen.add(x)
                    result.append((x,(s,t)))
        return result
    old=append(214,108)
    extra=append(320,164)
    state=714309+17*p
    for i in range(len(extra)-1,0,-1):
        state=(1664525*state+1013904223)&0xffffffff
        j=state%(i+1)
        extra[i],extra[j]=extra[j],extra[i]
    return old,extra


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("window",type=Path)
    parser.add_argument("unit_checker",type=Path)
    parser.add_argument("cover_checker",type=Path)
    parser.add_argument("--part",choices=("both","units","covers"),default="both")
    parser.add_argument("--parity",type=int,choices=(0,1))
    args=parser.parse_args()
    data=json.loads(args.window.read_text())
    basis=json.loads((HERE/"weight11-residue-partitions.json").read_text())
    extras=json.loads((HERE/"weight11-extra-prime-factors.json").read_text())
    domain=json.loads((HERE/"weight11-extended-input.json").read_text())
    base=load("larger_conductor","conductor-wildcards.py")
    quota=load("larger_quota","verify-period-quotas.py")
    window=load("larger_grid","verify-conductor-window.py")
    block=load("larger_block","verify-conductor-partitions.py")
    cover=load("larger_solver","wildcard-cover.py")
    certs={**basis["prime_certificates"],**extras["additional_certificates"]}
    prime=load("larger_prime","check-pocklington.py").verifier(certs)
    qr,census,groups,_=block.setup(basis,HERE/basis["base_quota"],base,quota,window)
    for folder in data["windows"]:
        p=folder["parity"]
        if args.parity is not None and args.parity!=p:
            continue
        old,additional=coordinates(p)
        grid=old+additional[:folder["prefix"]]
        reject=set(folder["discarded"])
        assert len(reject)==len(folder["discarded"]) and all(0<=i<len(grid) for i in reject)
        good=[z for i,z in enumerate(grid) if i not in reject]
        assert len(good)==folder["samples"]
        knowns={}
        cofactor={}
        counts={}
        for i in domain[p]["group_ids"]:
            g=qr["groups"][i]
            minprime=g["cutoff"]+1
            a=groups[0,i]
            rem=int(a["free"])*prod(int(b["part"]) for b in a["blocks"])
            known=list(g["factors"])
            recovered=[]
            if "remaining_prime" in g:
                recovered.append(int(g["remaining_prime"]))
            for parity in (0,1):
                for b in groups[parity,i]["blocks"]:
                    if b["proof"] in ("pocklington","prime-by-lower-bound"):
                        recovered.append(int(b["display"]))
            for q in extras["group_factors"].get(str(i),[]):
                assert prime(int(q))
                recovered.append(int(q))
            for q in folder["inferred"].get(str(i),[]):
                q=int(q)
                assert 1<q and (q<minprime**2 or prime(q))
                recovered.append(q)
            for q in dict.fromkeys(recovered):
                assert rem%q==0
                known.append(q)
                while rem%q==0:
                    rem//=q
            cofactor[i]=rem
            counts[i]=quota.product_bound(rem,minprime)
            knowns[i]=known
        if args.part in ("both","units"):
            joint=prod(cofactor.values())
            block.check_units(args.unit_checker,joint,p,[pair for _,pair in good])
        for r in data["cases"]:
            if r["parity"]!=p or r["window_prefix"]!=folder["prefix"]:
                continue
            m=r["M"]
            assert m in domain[p]["conductors"] and r["feasible"] is False
            moduli=list(census[str(m)]["ps"])
            ids=qr["cases"][str(m)]["groups"]
            for i in ids:
                moduli.extend(knowns[i])
            w=sum(counts[i] for i in ids)
            assert len(moduli)==r["column_count"] and w==r["wildcards"] and r["samples"]==len(good)
            if args.part in ("both","covers"):
                tables=[]
                for q in moduli:
                    residues=[v%q for v,_ in good]
                    labels={v:i for i,v in enumerate(sorted(set(residues)))}
                    tables.append([labels[v] for v in residues])
                if r.get("split_prefix")==[3,5]:
                    assert moduli[:2]==[3,5]
                    options=["--split-two"]
                else:
                    options=["--rounds",str(r["rounds"]),"--sparse-cap",str(r["sparse_cap"])]
                binary=args.cover_checker
                if r.get("method")=="triple-union":
                    binary=HERE/"grouped-residue-cover.mjs"
                    options=["--rounds",str(r["rounds"]),"--sparse-cap",str(r["sparse_cap"]),
                             "--group-limit",str(r["group_limit"])]
                proc=subprocess.run([str(binary),*options],input=cover.serialize(len(good),w,tables),
                                    text=True,capture_output=True,check=True)
                outcome=json.loads(proc.stdout)
                assert outcome["feasible"] is False
                print("excluded",p,m,r["window_prefix"],len(good),outcome["nodes"],flush=True)


if __name__=="__main__":
    main()
