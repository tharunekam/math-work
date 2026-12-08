"""Render the compact price certificates as independently checkable Lean modules."""
import gzip
import json
from pathlib import Path
import sys
inp,directory=map(Path,sys.argv[1:])
rows=json.loads(gzip.decompress(inp.read_bytes()))
def arr(xs):
    chunks=[", ".join(map(str,xs[i:i+16])) for i in range(0,len(xs),16)]
    return "["+",\n      ".join(chunks)+"]"
for arm in ("X","Y"):
    group=[r for r in rows if r["arm"]==arm]
    for off in range(0,len(group),8):
        mod="Support26407PackingPrice"+arm+str(off//8)
        batch=group[off:off+8]
        lines=["prelude","import Support26407PackingPrices","","namespace "+mod,"open Support26407PackingPrices","set_option maxRecDepth 65536","set_option maxHeartbeats 8000000",""]
        names=[]
        for r in batch:
            n="row"+str(r["mask"]);names.append(n)
            lines+=["def "+n+" : PriceRow :=", "  ⟨"+str(r["mask"])+", "+arr(r["anchors"])+",", "    "+arr(r["prices"])+",", "    #"+arr(r["weights"])+", "+str(r["upper"])+"⟩",""]
        lines+=["def data : List PriceRow := "+arr(names),"","theorem valid : ∀ r ∈ data, r.valid = true := by","  have pass : data.all PriceRow.valid = true := by decide +kernel","  exact List.all_eq_true.mp pass","","#print axioms valid","end "+mod]
        (directory/(mod+".lean")).write_text("\n".join(lines)+"\n")
