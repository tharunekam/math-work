"""Exact single-cut witnesses for every coordinate order on all Vega16 independent faces."""
from fractions import Fraction
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import json

here=Path(__file__).parent
raw=(here/"six-cuts-and-folds.json").read_bytes()
assert sha256(raw).hexdigest()=="7285dde2a30fc356d89c9ac4322c94803600ab2aee9f5fc0e46697a63050f9a7"
graph=json.loads(raw)["rows"]
V=range(16)
def members(m): return [v for v in V if m>>v&1]
def edges(m): return sum((graph[v]&m).bit_count() for v in members(m))//2
costs={m:edges(m) for m in range(1,65536)}
uniform={m:e for m,e in costs.items() if m.bit_count()==8}
assert len(uniform)==12870 and min(uniform.values())==4
optimal=[m for m,e in uniform.items() if e==4]
assert len(optimal)==27
independent={m for m,e in costs.items() if e==0}
maximal=[m for m in sorted(independent) if all((m|1<<i) not in independent for i in V if not m>>i&1)]
assert len(maximal)==30
degree={p:[(graph[i]&p).bit_count() for i in V] for p in optimal}
# Twice the summed degrees of the n/2 smallest members, allowing a last half member.
# At the corresponding uniform-on-n corner the degree cost of a half is this sum/(2n).
ok={}
for mask in independent:
    n=mask.bit_count()
    winners=set()
    for p in optimal:
        low=sorted(degree[p][j] for j in members(mask))
        total=2*sum(low[:n//2])+(low[n//2] if n%2 else 0)
        if total<=n:winners.add(p)
    ok[mask]=winners
ledger=[]
for m in maximal:
    for order in permutations(members(m)):
        mask=0;active=set(optimal)
        for i in order:
            mask|=1<<i
            active&=ok[mask]
        assert active
        ledger.append([m,list(order),min(active)])
assert len(ledger)==5808
encoded=json.dumps(ledger,separators=(",",":")).encode()
print(json.dumps({"graph_sha256":sha256(raw).hexdigest(),"uniform_extreme_halves":len(uniform),
                  "uniform_minimum_unordered":"1/64","uniform_minimizers":len(optimal),
                  "independent_supports":len(independent),"maximal_faces":len(maximal),
                  "ordered_simplexes":len(ledger),"chosen_original_cut_counts":len({t[2] for t in ledger}),
                  "explicit_witness_ledger_sha256":sha256(encoded).hexdigest()},indent=2))
