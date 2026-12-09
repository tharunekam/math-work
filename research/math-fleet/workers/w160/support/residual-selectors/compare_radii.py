"""Compare exact single-half and complementary-pair L1 radii at all 524 centers."""
import json
import re
import sys
from fractions import Fraction as F
from pathlib import Path

here = Path(__file__).resolve().parent
edges = json.loads(Path(sys.argv[1]).read_text())["edges"]
singles = [(int(d), list(map(int, x.split(",")))) for d,x in
           re.findall(r"⟨(\d+), #\[([0-9, ]+)\]⟩", (here/"ResidualSelectors.lean").read_text())]
pairs = [(int(d), list(map(int, x.split(","))), list(map(int, y.split(",")))) for d,x,y in
         re.findall(r"⟨(\d+), #\[([0-9, ]+)\], #\[([0-9, ]+)\]⟩", (here/"ResidualPairs.lean").read_text())]
origins = json.loads((here/"origins.json").read_text())
assert (len(singles),len(pairs),len(origins)) == (485,524,524)
def score(x):
    return 2*sum(x[a]*x[b] for a,b in edges)
rows = []
for i, (mask, group, idx, *_) in enumerate(origins):
    d,x = singles[97*group+idx]
    e,u,v = pairs[i]
    assert 2*sum(x)==d and 2*sum(u)==2*sum(v)==e
    assert all(a>=0 for a in x+u+v)
    assert all(e*a <= d*(b+c) for a,b,c in zip(x,u,v,strict=True))
    A = 2*(F(1,25)-F(score(x),d*d))
    B = 2*(F(2,25)-F(score(u)+score(v),e*e))
    assert A>0 and B>0
    rows.append((mask,A,B))
best = [max(a,b) for _,a,b in rows]
result = dict(centers=len(rows), single_better=sum(a>b for _,a,b in rows),
              pair_better=sum(b>a for _,a,b in rows), ties=sum(a==b for _,a,b in rows),
              min_single=str(min(a for _,a,b in rows)), min_pair=str(min(b for _,a,b in rows)),
              min_combined=str(min(best)), max_combined=str(max(best)),
              minimizing_indices=[i for i,x in enumerate(best) if x==min(best)])
assert result == dict(centers=524,single_better=24,pair_better=498,ties=2,min_single="19/3200",
                      min_pair="21/2560",min_combined="21/2560",max_combined="1147/11760",minimizing_indices=[110])
print(json.dumps(result,indent=2))
