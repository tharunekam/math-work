"""Check the additional fractional covers for every competing split below 17."""
import json
from pathlib import Path
from collections import defaultdict
primes=(3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73)
data=json.loads(Path(__file__).with_name("adaptive-fractional.json").read_bytes())
expected={(1,2,11,1),(1,2,11,4),(1,2,13,11),(2,4,11,7),(2,4,11,4),(2,4,13,7)}
seen=set()
for row in data:
    fixed=dict(row["fixed_classes"])
    ((a,u),(b,v),(p,r))=row["fixed_classes"]
    assert (a,b)==(3,5) and 0<=r<p
    key=(u,v,p,r)
    assert key in expected and key not in seen
    seen.add(key)
    den=int(row["den"])
    assert den>0
    holes=[i for i in range(1,96) if all(i%q!=cls for q,cls in fixed.items())]
    assert len(holes)==row["holes"]
    masses={}
    budgets=defaultdict(int)
    for q,cls,n in row["weights"]:
        n=int(n)
        assert q in primes and q not in fixed and 0<=cls<q and n>0
        assert (q,cls) not in masses
        masses[q,cls]=n
        budgets[q]+=n
    assert all(total<=den for total in budgets.values())
    assert all(sum(masses.get((q,i%q),0) for q in primes if q not in fixed)>=den for i in holes)
assert seen==expected
print(json.dumps({"positive_fractional_branches":len(data),"point_inequalities":sum(r["holes"] for r in data),
                  "positive_masses":sum(len(r["weights"]) for r in data)},sort_keys=True))
