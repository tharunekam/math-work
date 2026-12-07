"""Compare the bounded subset recursion with every original bit mask at every priced zero state."""
import json
from pathlib import Path
import sys

p = Path(sys.argv[1])
rows = json.loads((p / 'zero.prices.json').read_text())
counts = {"rows":0, "raw_powerset_subsets_all_modes":0, "active_subsets_all_modes":0, "visited_branches":0,
          "skipped_branches":0, "price_kept":0,"edge_kept":0,"special_kept":0}
for row in rows:
    z,H = int(row["z"]),int(row["H"])
    factors = list(map(int,row["state"]["X"]))
    size = len(factors)
    assert all(x>1 for x in factors)
    masks = []
    for mask in range(1<<size):
        product=1
        for i,f in enumerate(factors):
            if mask>>i&1: product*=f
        masks.append(product)
    for mode,upper,seed in [("price",H+1,2),("edge",z,2),("special",max(z-1,H)+1,6)]:
        kept=[]
        def visit(i, value,mask):
            counts["visited_branches"]+=1
            if value>upper:
                counts["skipped_branches"]+=1
                return
            if i==size:
                kept.append((mask,value))
                return
            visit(i+1,value,mask)
            visit(i+1,value*factors[i],mask|(1<<i))
        visit(0,seed,0)
        exact=[(i,seed*v) for i,v in enumerate(masks) if seed*v<=upper]
        assert sorted(kept)==exact
        counts["raw_powerset_subsets_all_modes"]+=len(masks)
        counts["active_subsets_all_modes"]+=len(kept)
        counts[mode+"_kept"]+=len(kept)
    counts["rows"]+=1
assert counts["rows"]==2214
print(json.dumps(counts,indent=2))
