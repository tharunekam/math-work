"""Check every arithmetic witness in the Lean input using only Python integers."""
import hashlib
import json
import math
from pathlib import Path
import re

root = Path(__file__).resolve().parent
source = (root / "BinarySmallResidues.lean").read_text(encoding="utf-8")
table = {int(d): int(f) for d,f in re.findall(r"^  \| (\d+) => (\d+)$", source, re.M)}
paths = {11: [397,199], 19:[229], 83:[997,499], 89:[1069], 113:[58309]}
spectrum = [23,41,53,97]
def prime(n):
    return n>=2 and all(n%q != 0 for q in range(2,math.isqrt(n)+1))
small = [n for n in range(2,128) if prime(n)]
assert set(small) == {2,3,5,*paths,*table}
rows=[]
for r in small:
    if r in table:
        f=table[r]
        assert pow(4,r,f)==f-1 and f%3==2 and math.gcd(f,2*5*math.prod(spectrum))==1
        rows.append({"index":r,"divisor_two_mod_three":f})
    elif r in paths:
        path=paths[r]
        assert pow(4,r,path[0])==path[0]-1
        assert all(prime(q) and q!=2 and q not in spectrum for q in path)
        assert all((q+1)%t==0 for q,t in zip(path,[*path[1:],5]))
        rows.append({"index":r,"path_to_second_five":[*path,5]})
    elif r==5:
        assert pow(4,5,25)==24
        rows.append({"index":r,"direct_square":25})
    elif r==2:
        rows.append({"index":r,"excluded_by":"odd m"})
    else:
        rows.append({"index":r,"allowed_before_residual_prime":3})
out={"small_primes":len(small),"independent_of_residual_prime":len(small)-1,
     "three_times_residual":[3*2657,3*3761],"rows":rows,
     "source_sha256":hashlib.sha256(source.encode()).hexdigest()}
print(json.dumps(out,indent=2))
