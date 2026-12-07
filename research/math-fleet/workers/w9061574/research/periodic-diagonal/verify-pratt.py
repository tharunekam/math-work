#!/usr/bin/env python3
"""Check the primitive-root certificates bottom up, using only integer arithmetic."""
import json
import math
from pathlib import Path
import sys


def verify(data):
    known = {2}
    for row in data["nodes"]:
        p = int(row["p"])
        g = int(row["g"])
        factors = [(int(q), int(e)) for q, e in row["factors"]]
        if not (p > 2 and 1 < g < p and factors and p not in known):
            raise ValueError(f"invalid node {p}")
        if any(q not in known or e <= 0 for q, e in factors):
            raise ValueError(f"unproved factor of {p}-1")
        if len(set(q for q, _ in factors)) != len(factors):
            raise ValueError(f"duplicate factor of {p}-1")
        if math.prod(q**e for q,e in factors) != p-1:
            raise ValueError(f"incomplete factorization of {p}-1")
        if pow(g,p-1,p) != 1 or any(pow(g,(p-1)//q,p)==1 for q,_ in factors):
            raise ValueError(f"invalid order witness modulo {p}")
        known.add(p)
    m = int(data["multiplier"])
    k, l = data["k"], data["l"]
    n = int(data["target"])
    if min(k,l)<0 or math.gcd(m,6)!=1 or 2**k*3**l*m+1!=n or n not in known:
        raise ValueError("invalid exponent pair or target")
    return n


if __name__ == "__main__":
    name = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("cert-residue-pratt.json")
    print(verify(json.loads(name.read_text())), "is prime")
