"""Check the period-720 progression, its three translated packets and eight exceptions."""
from math import gcd
from pathlib import Path
import json
here = Path(__file__).parent
data = json.loads((here / "stripe-720-4312.json").read_text())
def valid(row):
    p,e,a,b,c,g = row
    return pow(g,a,p) == 2 and pow(g,b,p) == 3 and pow(g,e,p) == 1
m, M, bound = 1,6,0
seen = set()
for row in data["ordinary"] + data["broad"] + data["middle"] + data["last"]:
    p,e,a,b,c,g = row
    assert valid(row)
    r = -pow(g,-c,p) % p
    if p in seen:
        assert m % p == r
        continue
    assert gcd(p,M) == 1
    m += M * ((r-m)*pow(M,-1,p) % p)
    M *= p
    bound = max(bound,p)
    seen.add(p)
assert str(M)==data["modulus"] and str(m)==data["seed"] and m>bound and m%6==1
for p,e,a,b,c,g in data["ordinary"]:
    assert a*4320%e==0 and b*720%e==0
gaps = [k for k in range(4320)
        if all(a*k%e!=c for p,e,a,b,c,g in data["ordinary"])
        and k%60!=26 and k%180!=6 and k%720!=123]
assert gaps == data["exceptions"]
for name, start, step, period in [("broad",26,60,140),("middle",6,180,3),("last",123,720,36)]:
    rows=data[name]
    assert all(a*step*period%e==0 and b*720*period%e==0 for p,e,a,b,c,g in rows)
    for u in range(period):
        for v in range(period):
            assert any((a*(start+step*u)+b*720*v)%e == c for p,e,a,b,c,g in rows)
print(len(seen),"CRT factors",4320-len(gaps),"of 4320 full horizontal classes")
print("unresolved residues",gaps)
