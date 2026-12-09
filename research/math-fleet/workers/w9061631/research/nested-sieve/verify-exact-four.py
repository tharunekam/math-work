"""Check the saved prime and masked-nested certificates using integer arithmetic."""
import json, math, re, sys
from pathlib import Path
root=Path(__file__).parent
source=(root/"NestedFiniteBankEscape.lean").read_text()
masks=[tuple(map(int,x)) for x in re.findall(r"\(([0-9]+),([0-9]+)\)", next(l for l in source.splitlines() if l.startswith("def original : List ")))]
assert len(masks)==25
for sample in json.loads((root/"exact-four-primes.json").read_text())["samples"]:
    p,F,c=(int(sample[k]) for k in ["prime","knownFactor","cofactor"])
    B=sample["B"]; known=1; seen=set()
    for q,e,a in sample["pocklington_q_exponent_base"]:
        assert q not in seen and q>=2 and e>0 and all(q%i for i in range(2,math.isqrt(q)+1))
        assert pow(a,p-1,p)==1 and math.gcd(pow(a,(p-1)//q,p)-1,p)==1
        known*=q**e;seen.add(q)
    assert known==F and F*c==p-1 and F**2>p
    assert p%278460==1 and all(mask>>(p%m)&1 for m,mask in masks)
    assert all(p%d==1%d and p%(5*d)==1 for d in range(1,B+1))
    assert not any((s*p+1)%d==0 and ((d+1)%(5*s)==0 or (p+d)%(5*s)==0) for s in range(1,B+1) for d in range(1,B+1))
    exact=next(u for u in range(1,132) if (u*p+1)%4==0 and (p+4)%(5*u)==0)
    assert exact==sample["firstSecondMultiplierAtFour"]==131
    print(f"least multiplier={exact}  B={B}  p={p}  {len(seen)} Pocklington bases verified")
