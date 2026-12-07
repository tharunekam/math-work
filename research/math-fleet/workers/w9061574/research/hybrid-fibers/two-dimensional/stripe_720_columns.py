"""Exact lower bound for whole protected horizontal columns on the period-720 stripe."""
import json
from math import gcd,prod
from pathlib import Path
from runpy import run_path
here=Path(__file__).parent
base=run_path(str(here/"stripe_720_4312.py"))
m,M=base["m"],base["M"]
ks=base["gaps"]
d=json.loads((here/"stripe-720-columns.json").read_text())
periods=[]
for packet in d["packets"]:
    N,rows,claimed=packet["period"],packet["rows"],packet["covered"]
    assert all(gcd(N,x)==1 for x in periods)
    periods.append(N)
    for p,e,a,b,c,g in rows:
        assert base["valid"]([p,e,a,b,c,g]) and gcd(M,p)==1
        assert (a*4320*N)%e==(b*720*N)%e==0
        r=-pow(g,-c,p)%p
        m+=M*((r-m)*pow(M,-1,p)%p)
        M*=p
        assert m>p
    for k,good in zip(ks,claimed,strict=True):
        assert len(set(good))==len(good) and all(0<=x<N for x in good)
        for x in good:
            for v in range(N):
                assert any((a*(k+4320*x)+b*720*v)%e==c for p,e,a,b,c,g in rows)
total=4320*prod(periods)
unresolved=sum(prod(pkt["period"]-len(pkt["covered"][i]) for pkt in d["packets"]) for i in range(len(ks)))
assert (str(total),str(unresolved),str(total-unresolved))==(d["total"],d["missing"],d["guaranteed"])
assert str(m)==d["seed"] and str(M)==d["modulus"] and m%6==1
assert (total-unresolved)*1000>999*total
print(f"At least {total-unresolved}/{total} entire horizontal columns, every vertical multiple of 720")
