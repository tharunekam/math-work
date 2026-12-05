"""Independently verify prime-period quotas for the normalized conductor census."""
from argparse import ArgumentParser
from functools import lru_cache
from importlib.util import module_from_spec,spec_from_file_location
from math import gcd,isqrt
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
sys.set_int_max_str_digits(0)

def load_base():
    spec=spec_from_file_location("period_quota_conductors",HERE/"conductor-wildcards.py")
    base=module_from_spec(spec)
    spec.loader.exec_module(base)
    return base

def product_bound(value,minimum):
    result=0
    while value>=minimum:
        result+=1
        value//=minimum
    return result

def primitive_parts(m,value,fib_pair):
    n=6*m
    ds={d for j in range(1,isqrt(n)+1) if n%j==0 for d in (j,n//j)}
    groups=[]
    for d in sorted(ds):
        if value==1:
            break
        a,b=fib_pair(d)
        key=gcd(gcd(value,a),b-1)
        part=1
        g=key
        while g>1:
            part*=g
            value//=g
            g=gcd(value,key)
        if part>1:
            groups.append((d,part))
    assert value==1
    return groups

def candidates(d,cutoff,small):
    """Sieve both arithmetic progressions; all entries exceed sqrt(cutoff)."""
    assert 10**6<=cutoff<=10**12
    for step,r in ((d,1),(d//gcd(d,2),-1)):
        lo=(10**6-r)//step+1
        hi=(cutoff-r)//step
        if hi<lo:
            continue
        flags=bytearray(b"\1")*(hi-lo+1)
        for p in small:
            if p*p>cutoff:
                break
            if step%p==0:
                continue
            first=(-r*pow(step,-1,p)-lo)%p
            if first<len(flags):
                flags[first::p]=bytes((len(flags)-1-first)//p+1)
        for i,allowed in enumerate(flags):
            if allowed:
                yield (lo+i)*step+r

def verify(receipt,census,base):
    groups=receipt["groups"]
    assert len(groups)==receipt["distinct_groups"]
    small=base.sieve(10**6)
    known={}
    bounds={}
    for m in sorted(map(int,census)):
        row=receipt["cases"][str(m)]
        case=census[str(m)]
        primitive=primitive_parts(m,int(case["rem"]),base.fibonacci_pair)
        assert len(primitive)==len(row["groups"])
        caps=0
        for (d,part),group_id in zip(primitive,row["groups"]):
            info=groups[group_id]
            assert info["period"]==d
            if group_id in known:
                assert known[group_id]==(d,part)
            else:
                cutoff=info["cutoff"]
                unmatched=part
                expected=set(info["factors"])
                assert len(expected)==len(info["factors"])
                if cutoff==10**6:
                    assert not expected
                else:
                    for p in candidates(d,cutoff,small):
                        if unmatched%p:
                            continue
                        assert p in expected
                        expected.remove(p)
                        while unmatched%p==0:
                            unmatched//=p
                        if unmatched==1:
                            break
                    assert not expected
                cap=len(info["factors"])+product_bound(unmatched,cutoff+1)
                assert cap==info["quota"]
                assert cap<=product_bound(part,10**6+1)
                if "remaining_prime" in info:
                    assert unmatched==int(info["remaining_prime"]) and 1<unmatched<(cutoff+1)**2
                known[group_id]=(d,part)
            caps+=info["quota"]
        assert caps==row["quota"] and caps<=case["quota"]
        bounds[m]=caps
    assert len(known)==len(groups)
    return bounds

if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("receipt",type=Path)
    args=parser.parse_args()
    receipt=json.loads(args.receipt.read_text())
    base=load_base()
    census,_=base.factor_small(receipt["weight"],json.loads((HERE/"trial-hints.json").read_text()))
    bounds=verify(receipt,census,base)
    print("verified",len(bounds),"conductor quotas;",len(receipt["groups"]),"exact-period groups; maximum",max(bounds.values()))
