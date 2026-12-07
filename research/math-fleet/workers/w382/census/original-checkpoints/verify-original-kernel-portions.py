"""Reconstruct the original kernel portions from its accepted base and key counts."""
import json, sys
from pathlib import Path
root=Path(sys.argv[1])
receipt=json.loads(Path(sys.argv[2]).read_text())
manifest=json.loads((root/receipt["manifest"]).read_text())["lanes"]
counts=[list(map(int,line.split())) for line in (root/receipt["independent"]).read_text().splitlines()]
assert all(i==r[0] for i,r in enumerate(counts))
assert set(receipt["allCancelled"])-set(receipt["previouslyCovered"])=={r["lane"] for r in receipt["rows"]}
totals=dict(words=0,nodes=0,nonempty=0,units=0,oversize=0)
for lane in receipt["rows"]:
    row=manifest[lane["lane"]]; assert row==lane["manifest"]
    assert [s for s in lane["steps"] if s[1]=="cancelled"]==[["Compile the finite decision and audit its axioms","cancelled"]]
    assert [s[1] for s in lane["steps"] if "upload-artifact" in s[0]]==["skipped","skipped"]
    pos=row["first"]
    for u in lane["units"]:
        assert pos==u["first"]<u["stop"]<=row["stop"]
        sub=counts[pos:u["stop"]]; pos=u["stop"]
        assert (sum(x[1] for x in sub),sum(x[2] for x in sub))==(u["words"],u["front_nodes"])
        assert u["oversize"]==(u["words"]>12000 or u["front_nodes"]>600000)
        if u["oversize"]: assert len(sub)==1
        totals["units"]+=1; totals["oversize"]+=u["oversize"]
        totals["words"]+=u["words"]; totals["nodes"]+=u["front_nodes"]
        totals["nonempty"]+=sum(x[1]>0 for x in sub)
    assert pos==row["stop"]
assert totals==receipt["totals"];print(totals)
