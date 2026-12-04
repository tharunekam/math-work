#!/usr/bin/env python3
"""Exact arithmetic audit of the currently known q=7841 successor chain.

No claim that this chain alone contradicts the full Lean hypotheses.
"""
import json
from collections import defaultdict
from pathlib import Path
from sympy import factorint, isprime

root = Path(__file__).resolve().parent
queue = [470461,313,157,79]
seen = set()
rows = []
incoming = defaultdict(list)
while queue:
    s = queue.pop(0)
    if s in seen or s in (2,5):
        continue
    seen.add(s)
    factors = {int(k):int(v) for k,v in factorint(s+1).items()}
    assert bool(isprime(s))
    product = 1
    for p,e in factors.items():
        assert bool(isprime(p))
        product *= p**e
        incoming[p].append({"source":s,"valuation":e})
        if p not in (2,5):
            queue.append(p)
    assert product == s+1
    rows.append({"s":s,"s_prime":True,"factorization":factors})
incoming[313].append({"source":"5^4", "valuation":1})
incoming[5].append({"source":"2^a+1, a=2 mod4", "valuation":1})
collisions = {p:v for p,v in incoming.items()
              if p not in (2,5) and sum(x["valuation"] for x in v)>1}
result = {"q":7841,"initial_factor":470461,
          "initial_divisor_verified":pow(2,2*7841,470461)==470461-1,
          "rows":rows,"incoming_odd_factors":{p:v for p,v in incoming.items() if p!=2},
          "non5_odd_collision":collisions,
          "forced_5_valuation":sum(x["valuation"] for x in incoming[5]),
          "available_5_valuation":4,
          "conclusion":"No contradiction from the currently known successor closure alone."}
(root/"chain-audit-7841.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result,indent=2))
