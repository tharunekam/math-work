"""Independently verify exact least multipliers, all 25 masks, and Pocklington certificates."""
import hashlib,json,math,re
from pathlib import Path
root=Path(__file__).parent
source=(root/"NestedFiniteBankEscape.lean").read_text()
pairs=[tuple(map(int,t)) for t in re.findall(r"\(([0-9]+),([0-9]+)\)",next(l for l in source.splitlines() if l.startswith("def original : List ")))]
assert len(pairs)==25
def is_prime(n):
    return n>=2 and all(n%i for i in range(2,math.isqrt(n)+1))
for row in json.loads((root/"prescribed-four.json").read_text())["examples"]:
    q=row["q"];p=int(row["prime"]);F=int(row["knownFactor"]);co=int(row["cofactor"])
    assert is_prime(q) and q%4==3 and q>127 and F*co+1==p and F*F>p
    powers={};product=1
    for r,e,a in row["pocklington_q_exponent_base"]:
        assert r not in powers and is_prime(r) and e>0
        assert pow(a,p-1,p)==1 and math.gcd(pow(a,(p-1)//r,p)-1,p)==1
        powers[r]=e;product*=r**e
    assert product==F
    assert p%278460==1 and all(mask>>(p%m)&1 for m,mask in pairs)
    assert all((p-1)%(5*s)==0 for s in range(1,q))
    used=[s for s in range(1,q+1) if (s*p+1)%4==0 and (p+4)%(5*s)==0]
    assert used==[q]
    print(f"q={q}  digits={len(str(p))}  factors={len(powers)}  cofactor={co}  least={used[0]}")
