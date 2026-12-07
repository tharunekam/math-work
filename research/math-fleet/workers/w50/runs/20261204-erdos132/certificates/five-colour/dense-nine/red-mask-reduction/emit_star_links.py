"""Generate the checked join between viable spokes and actual geometric obstructions."""
import hashlib
import json
import runpy
import sys
from pathlib import Path

here=Path(__file__).resolve().parent
catalogue,out=map(Path,sys.argv[1:3])
out.mkdir(exist_ok=True,parents=True)
# Use exactly the same serialized obstruction entries as the original checker.
bank=runpy.run_path(str(here/"emit_rejections.py"))
data=bank["data"]
models=bank["models"]
encode=bank["encode"]
pack=bank["pack"]
joint=bank["joint"]
groups=[(0,g) for g in data["high_masks"]]+[(1,g) for g in data["partners"]]+[(2,g) for g in data["double_roots"]]+[(3,g) for g in data["double_roots"]]
def mk(xs):return "⟨"+",".join(map(str,xs))+"⟩"
def arr(xs):return "["+",".join(map(str,xs))+"]"
ns="Erdos132.NineStarLink"
output=[]
for i,(kind,g) in enumerate(groups):
    a,b=g["id"],g["rare"]
    h={}
    root=[3 if t==b else h.setdefault(t,len(h)) for t in map(int,models[a])]
    n=7 if kind<2 else 6
    assert len(root)==n*(n-1)//2
    x=g.get("high",0)
    if kind==0:
        candidates=[(u,0) for u in g["credible"]]
        live=[t["high"] for t in data["partners"] if (t["id"],t["rare"])==(a,b)]
        leaves=[(w,0,0,encode(n,s,hit)) for rid,c,w,s,hit in data["high_obstructions"] if (rid,c)==(a,b)]
    elif kind==1:
        candidates=[(u,c) for u,cs in g["credible"] for c in cs]
        live=[]
        leaves=[(v,w,e,encode(n+1,s,hit)) for rid,c,v,w,e,s,hit in data["final_words"] if (rid,c,v)==(a,b,x)]
    elif kind==2:
        candidates=[(u,0) for u in g["credible"]]
        live=g["kept"]
        leaves=[(w,0,0,encode(n,s,hit)) for rid,c,w,s,hit in data["double_obstructions"] if (rid,c)==(a,b)]
    else:
        candidates=[]
        live=[]
        leaves=[(w,z,e,encode(n+1,*joint(row))) for row in data["double_pair_cover"] for rid,c,w,z,e,_ in [row] if (rid,c)==(a,b)]
    refuse=[mk([v,z,e,mk(witness)]) for v,z,e,witness in leaves]
    expected={(u,c) for u,c in candidates if u not in live}
    actual={(w,e) if kind==1 else (v,0) for v,w,e,_ in leaves}
    if kind<3:assert expected==actual
    lines=["module","public import NineStarLink","public section","namespace "+ns,
           "set_option maxHeartbeats 0","set_option maxRecDepth 200000",
           f"@[expose] def family{i} : Family := "+mk([n,pack(root,5),kind,x,arr("("+str(u)+","+str(c)+")" for u,c in candidates),arr(live),arr(refuse)]),
           f"theorem fit{i} : checked family{i}=true := by decide +kernel",
           f"theorem coverage{i} : covers family{i}=true := by decide +kernel",
           "end "+ns,f"#print axioms {ns}.fit{i}",f"#print axioms {ns}.coverage{i}"]
    module="NineStarLinks"+str(i)
    (out/(module+".lean")).write_text("\n".join(lines)+"\n",encoding="utf-8")
    output.append({"module":module,"group":i,"kind":kind,"root":a,"mark":b,"prior":x,
        "candidates":len(candidates),"live":len(live),"linked":len(leaves)})
assert len(groups)==163 and sum(z["linked"] for z in output)==1601
assert sum(z["candidates"] for z in output)==545+415+736
assert sum(z["live"] for z in output)==29+420
(out/"linked-refusals.json").write_text(json.dumps(output,indent=2)+"\n")
