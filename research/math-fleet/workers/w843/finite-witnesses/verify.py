"""Audit Hagedorn-based witnesses directly from the source arrays and CRT endpoints."""
from hashlib import sha256
import json
from math import gcd, isqrt, prod
from pathlib import Path
import re
import sys

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))

def main():
    base = Path(__file__).resolve().parent
    data = json.loads((base/"input.json").read_bytes())
    checks = []
    for row in data["forms"]:
        q, length = row["cutoff"], row["length"]
        left, right, period = map(int, (row["left"], row["right"], row["primorial"]))
        primes = [p for p in range(2, q+1) if prime(p)]
        assert primes[-1] == q and len(primes) == row["prime_index"]
        assert period == prod(primes) and 0 <= left < period
        assert right-left == length+1 and gcd(left,period) == gcd(right,period) == 1
        leaf = base/("Gap"+str(q)+".lean")
        source = leaf.read_text(encoding="utf-8")
        assert sha256(leaf.read_bytes()).hexdigest() == data["source_sha256"]["Gap"+str(q)]
        divisors = list(map(int,re.search(r"private def divisors : Array ℕ := #\[([^\]]*)\]",source).group(1).split(",")))
        assert len(divisors) == length
        for i,p in enumerate(divisors, 1):
            assert p in primes and p == next(k for k in primes if (left+i) % k == 0)
            assert gcd(left+i,period) > 1 and i % p == (-left) % p
        checks.append({"cutoff":q,"length":length,"checked_divisors":len(divisors),"coprime_endpoints":True})
    assert [(r["cutoff"],r["length"]) for r in checks] == [
        (149,431),(151,449),(157,475),(163,491),(167,509),(173,537),(179,549),(181,573),
        (191,599),(193,615),(197,641),(199,659),(211,685),(223,717),(227,741)]
    assert sum(r["length"] for r in checks) == 8671
    proof = {"source":"Hagedorn (2009), Table 4","rows":checks,"total_sites":8671,"lean_kernel":None}
    Path(sys.argv[1]).write_text(json.dumps(proof,indent=2)+"\n",encoding="utf-8")
    print("W843_EXPLICIT_CRT",len(checks),proof["total_sites"])

if __name__ == "__main__":
    main()
