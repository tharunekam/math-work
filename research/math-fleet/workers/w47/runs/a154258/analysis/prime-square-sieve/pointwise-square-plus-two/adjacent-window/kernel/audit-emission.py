"""Audit generated source numerals and interval assembly independently of the emitter and stock checker."""
import hashlib
import json
import math
import re
import sys
from pathlib import Path

src = Path(sys.argv[1])
manifest = json.loads((src/"manifest.json").read_text())
checked, primes = set(), set()
fib = [0,1]
while len(fib)<64:
    fib.append(fib[-2]+fib[-1])
lo, hi = manifest["start"], manifest["stop"]
covered = bytearray(hi-lo)
used, witnesses, predicates = set(), 0, {}
for name in manifest["order"]:
    text = (src/(name+".lean")).read_text()
    rec = manifest["modules"][name]
    assert hashlib.sha256(text.encode()).hexdigest()==rec["sha256"]
    imports = re.findall(r"^import (\w+)$",text,re.M)
    assert imports == rec["imports"] and all(i in checked or i in {"SquareCertificate","AdjacentCertificate"} for i in imports)
    checked.add(name)
    for match in re.finditer(r"theorem p(\d+) : Nat.Prime (\d+) :=\n  (.*)",text):
        n,q = map(int,match.group(1,2));assert q == n and q not in primes
        if match.group(3)=="by decide +kernel":
            assert n<100 and n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))
        else:
            m = re.fullmatch(r"certified (\d+) (\d+) (\d+) \[([\d, ]*)\]",match.group(3));assert m
            p,g,f=map(int,m.group(1,2,3));factors=[int(k) for k in re.findall(r"\d+",m.group(4))]
            assert n==p and 1<p<2**f and all(k in primes for k in factors) and math.prod(factors)==p-1
            assert pow(g,p-1,p)==1 and all(pow(g,(p-1)//k,p)!=1 for k in set(factors))
        primes.add(n)
    for match in re.finditer(r"private def rows(\d+) : List Row :=\n(.*?)\n\n",text,re.S):
        m = int(match.group(1));start=m
        for k,vals in re.findall(r"\.(composite|witness) ([\d ]+)",match.group(2)):
            assert lo<=m<hi and covered[m-lo]==0
            covered[m-lo]=1
            if k=="composite":
                d=int(vals);assert 1<d<m and m%d==0
            else:
                p,i,j=map(int,vals.split())
                assert p in primes and p%2 and min(i,j)>=2 and (fib[i]%2 or fib[j]%2)
                assert p+fib[i]+fib[j]**2==m*m+2
                if manifest.get("adjacent"):
                    assert (m-1)**2<p<m*m
                assert all(m%d for d in range(2,math.isqrt(m)+1))
                used.add(p);witnesses+=1
            m+=1
        pred = f"block{start}"
        assert re.search(rf"private theorem {pred} \(m : ℕ\) \(low : {start} ≤ m\) \(high : m < {m}\)",text)
        predicates[pred]=(start,m)
assert all(covered) and len(used)==witnesses==manifest["root_count"]
assert len(primes)==manifest["lucas_nodes"]
print(json.dumps(dict(covered_integers=len(covered),range=[lo,hi],prime_roots=witnesses,
       distinct_odd_prime_residuals=len(used),lucas_DAG_nodes=len(primes),certified_leaf_intervals=len(predicates),
       source_modules=len(checked),source_manifest_sha256=hashlib.sha256((src/"manifest.json").read_bytes()).hexdigest()),
       sort_keys=True))
