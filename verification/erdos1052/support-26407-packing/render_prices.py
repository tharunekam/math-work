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

# Keep the larger Y arrays in shared eight-entry blocks. Lean can elaborate
# the small literals once, and the price test traverses each weight list once.
for off in range(0,56,8):
    arm="Y"
    batch=[r for r in rows if r["arm"]==arm][off:off+8]
    mod="Support26407PackingPriceY"+str(off//8)
    blocks={}
    for r in batch:
        for i in range(0,len(r["weights"]),8):
            t=tuple(r["weights"][i:i+8])
            if t not in blocks:blocks[t]="b"+str(len(blocks))
    lines=["prelude","import Support26407PackingStream","","namespace "+mod,"open Support26407PackingPrices Support26407PackingStream","set_option maxRecDepth 65536","set_option maxHeartbeats 8000000",""]
    for chunk,n in blocks.items():
        lines+=["private def "+n+" : List Nat := "+arr(chunk)]
    defs=[]
    for r in batch:
        n="row"+str(r["mask"]);defs.append(n)
        seq=[blocks[tuple(r["weights"][i:i+8])] for i in range(0,len(r["weights"]),8)]
        lines+=["","def "+n+" : PriceRow :=", "  ⟨"+str(r["mask"])+", "+arr(r["anchors"])+",", "    "+arr(r["prices"])+",", "    ("+arr(seq)+" : List (List Nat)).flatten.toArray, "+str(r["upper"])+"⟩","",
                "private theorem "+n+"_ok : "+n+".valid = true :=","  valid_of_check (by decide +kernel : checkRow "+n+" = true)"]
    lines+=["","def data : List PriceRow := "+arr(defs),"","theorem valid : ∀ r ∈ data, r.valid = true := by","  intro r hr","  simp only [data, List.mem_cons, List.not_mem_nil, or_false] at hr","  rcases hr with "+" | ".join("rfl" for _ in defs)]+["  · exact "+n+"_ok" for n in defs]+["","#print axioms valid","end "+mod]
    (directory/(mod+".lean")).write_text("\n".join(lines)+"\n")
