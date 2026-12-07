"""Check merged period-4,5,7,11,13 conditional row certificates by explicit integer arithmetic."""
from math import gcd,prod
from pathlib import Path
from runpy import run_path
import json
here=Path(__file__).parent
root=run_path(str(here/"stripe_720_columns.py"))
base=root["base"]
data=base["data"]
ks=root["ks"]
coarse=root["d"]["packets"]
m,M=root["m"],root["M"]
cert=json.loads((here/"stripe-720-mixed.json").read_text())
for z in cert["extra"]:
    period=z["period"]
    fixed=[r for name in ("ordinary","broad","middle","last") for r in data[name]
           if 4320*r[2]*period%r[1]==0 and 720*r[3]*period%r[1]==0]
    fixed+=[r for pack in coarse if period%pack["period"]==0 for r in pack["rows"]]
    for p,e,a,b,c,g in z["rows"]:
        assert base["valid"]([p,e,a,b,c,g]) and gcd(M,p)==1
        assert 4320*a*period%e==0 and 720*b*period%e==0
        residue=-pow(g,-c,p)%p
        m+=M*((residue-m)*pow(M,-1,p)%p)
        M*=p
        assert m>p
    allrows=fixed+z["rows"]
    for k,good in zip(ks,z["covered"],strict=True):
        assert len(set(good))==len(good) and all(0<=u<period for u in good)
        for x in good:
            for v in range(period):
                assert any((a*(k+4320*x)+b*720*v)%e==c for p,e,a,b,c,g in allrows)
N=cert["period"]
internal=[z for z in coarse if N%z["period"]==0]+cert["extra"]
external=[z for z in coarse if N%z["period"]!=0]
assert all(N%z["period"]==0 for z in internal)
assert all(gcd(N,z["period"])==1 for z in external)
lists=[[set(z["covered"][i]) for z in internal] for i in range(len(ks))]
counts=[sum(all(x%z["period"] not in S for z,S in zip(internal,lists[i],strict=True)) for x in range(N)) for i in range(len(ks))]
assert counts==cert["per"]
total=4320*N*prod(z["period"] for z in external)
missing=sum(c*prod(z["period"]-len(z["covered"][i]) for z in external) for i,c in enumerate(counts))
assert str(m)==cert["seed"] and str(M)==cert["modulus"]
assert (str(total),str(missing),str(total-missing))==(cert["total"],cert["missing"],cert["guaranteed"])
print(f"At least {total-missing}/{total} whole horizontal columns; all vertical multiples of 720")

alpha=(2**7755)*(3**10800)
assert gcd(1+m*alpha,M*alpha)==1
print("Unprotected stripe point (7755,10800); gcd of its progression's residue and step is 1")
