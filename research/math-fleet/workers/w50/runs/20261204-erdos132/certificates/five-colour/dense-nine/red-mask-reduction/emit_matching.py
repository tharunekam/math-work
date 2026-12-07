"""Emit the matching-triangle exhaustion against the 354 verified forbidden pairs."""
import hashlib
import json
from pathlib import Path
import sys
source=Path(__file__).resolve().parent
cat,out=map(Path,sys.argv[1:3]);out.mkdir(exist_ok=True,parents=True)
def load(path,h):
    b=path.read_bytes();assert hashlib.sha256(b).hexdigest()==h
    return b.decode()
d=json.loads(load(source/"data.json","310ad5b0532f39e570eec8fc8d996662fa3298647dd01e289cb9deb51af34e8c"))
models={int(i):w for i,_,_,w in map(str.split,load(cat,"896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e").splitlines())}
def pack(s,base):return sum(int(c)*base**j for j,c in enumerate(s))
def mk(s):return "⟨"+",".join(map(str,s))+"⟩"
def arr(s):return "["+",".join(map(str,s))+"]"
def hist(w):return mk(w.count(i) for i in range(5))
def write(name,lines):(out/(name+".lean")).write_text("\n".join(lines)+"\n",encoding="utf-8")
manifest=[]
for gi,r in enumerate(d["double_roots"]):
    root,rare=r["id"],r["rare"]
    ordinary={}
    base=[3 if c==rare else ordinary.setdefault(c,len(ordinary)) for c in map(int,models[root])]
    h=[ordinary.get(c,-1) for c in range(4)];h[rare]=3
    for k in range(4):
        if h[k]<0: h[k]=next(z for z in range(4) if z not in h)
    radial=[]
    for word in r["kept"]:
        digits=[(word//5**i)%5 for i in range(6)]
        radial.append(mk([word,hist(digits),digits.index(4),digits.index(3) if 3 in digits else 6]))
    bad=[(x,y,c) for rid,hue,x,y,c,_ in d["double_pair_cover"] if (rid,hue)==(root,rare)]
    chunk="matching"+str(gi);name="DoubleCoverGroup"+str(gi)
    anchor=mk([mk([5,pack(base,5),root,pack(range(6),16),pack(h,8)]),0])
    ns="Erdos132.DoubleMatchingCover"
    lines=["module","public import DoubleTriangleCover","public section","namespace "+ns,
           "set_option maxHeartbeats 0","set_option maxRecDepth 100000",
           "@[expose] def "+chunk+" : Sheet := "+mk([anchor,hist(base),arr(radial),arr("("+",".join(map(str,b))+")" for b in bad)]),
           f"theorem rows{gi} : {chunk}.old=Erdos132.RedMask.anchorProfile {chunk}.anchor ∧ {chunk}.rows.all validRow=true := by decide +kernel",
           f"theorem sweep{gi} : sweep {chunk}=true := by decide +kernel",
           "end "+ns,f"#print axioms {ns}.rows{gi}",f"#print axioms {ns}.sweep{gi}"]
    write(name,lines);manifest.append({"index":gi,"id":root,"rare":rare,"module":name,"rows":len(radial),"pairs":len(bad)})
assert len(manifest)==34 and sum(g["rows"] for g in manifest)==420 and sum(g["pairs"] for g in manifest)==354
(out/"matching-cover.json").write_text(json.dumps(manifest,indent=2)+"\n")
