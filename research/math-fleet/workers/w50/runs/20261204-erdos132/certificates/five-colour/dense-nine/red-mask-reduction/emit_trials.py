"""Generate all 37,633 row projections and the complete bitmask guards."""
import hashlib
import itertools
import json
from pathlib import Path
import sys

src=Path(__file__).resolve().parent
base=src.parent.parent/"four-colour-amalgamation"
catalogue,out=map(Path,sys.argv[1:3]);out.mkdir(parents=True,exist_ok=True)
def read(p,h):
    r=p.read_bytes();assert hashlib.sha256(r).hexdigest()==h,str(p)
    return r.decode()
def js(p,h):return json.loads(read(p,h))
d=js(src/"data.json","310ad5b0532f39e570eec8fc8d996662fa3298647dd01e289cb9deb51af34e8c")
M={int(i):(int(n),w) for i,flag,n,w in map(str.split,read(catalogue,"896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e").splitlines())}
H={"3":"734965ba5d5a1a85a5ad32f9b9164721d014cfaa7f408fdf0088d2f8dc5d5e94","4":"8dfb3cf78a09bf37f149e1dbf7501a37ca29924c2bf96a90b2b74bf801d51922","5":"f70652e87397a88640942c3e4119de98de6327add3f04ae2de95465d10adcba9","6":"bbadab2d7da3583e6665616dbda7f4d2a50b702d5a62c2453cf1c8f6c8974110","7":"91a5428303395a36e0e37ccd483136063a332c13ff0391dfd274325973936449","8":"a0bb963f90449885e87355c2d0782669d0f34f9e600b7f2bba0371b9e5b00eb8"}
anchors={}
for m,h in H.items():
    anchors.update(js(base/"anchors"/("level"+m+".json"),h))
extra=js(src/"supplement-manifest.json","a0ce6e20292cfeede454918d117355e728567f9e0a0fd988dac990db30591679")
for p in extra["pages"]:anchors.update(js(src/p["name"],p["sha256"]))
def pack(v,b):return sum(int(c)*b**i for i,c in enumerate(v))
def arr(v):return "["+",".join(map(str,v))+"]"
def typ(v):return "⟨"+",".join(map(str,v))+"⟩"
def tab(word):return [word.count(k) for k in range(5)]
def digits(z,n):return [(z//5**i)%5 for i in range(n)]
def red(w,n):return sum(1<<i for i,c in enumerate(digits(w,n)) if c==4)
def show(name,lines):(out/(name+".lean")).write_text("\n".join(lines)+"\n",encoding="utf-8")
ns="Erdos132.RedMask";manifest=[]
groups=[(0,g) for g in d["high_masks"]]+[(1,g) for g in d["partners"]]+[(2,g) for g in d["double_roots"]]
for number,(kind,g) in enumerate(groups):
    root,rare=g["id"],g["rare"]
    n,oldWord=M[root];ordinary={}
    word=[3 if c==rare else ordinary.setdefault(c,len(ordinary)) for c in map(int,oldWord)]
    weights=g.get("weight",[0,0,0]);level=g.get("level",0);prior=g.get("high",0)
    desired=g["credible"] if kind==1 else [(code,[0]) for code in g["credible"]]
    found={};pages=[];cases=0
    for numberMask,maskRow in enumerate(g["masks"]):
        rawMask,aid,sites,fwd,count,feasible=maskRow
        mask=1<<rawMask if kind==2 else rawMask
        back=[fwd.index(i) for i in range(4)]
        frame=typ([n-1,pack(word,5),aid,pack(sites,16),pack(back,8)])
        selected=[(x,c) for x,cc in desired if red(x,n)==mask for c in cc]
        rows=anchors[str(aid)]["words"]
        assert len(rows)==count
        assert feasible==len(set(x for x,c in selected))
        key="trial"+str(number)+"_"+str(numberMask)
        banks=arr("("+str(x)+","+str(c)+")" for x,c in selected)
        declaration="@[expose] def "+key+" : Trial := "+typ([
            typ([frame,mask]),len(sites),prior,kind,typ(weights),level,typ(tab(word)),
            typ(tab(digits(prior,n))),arr(pack(r,4) for r in rows),banks])
        found[mask]=key
        pages.append((key,declaration))
        cases+=count
    module="RedSpokeGroup"+str(number)
    guards="masks"+str(number)
    lines=["module","public import RedSpokeTrial","public section","namespace "+ns,
           "set_option maxHeartbeats 0","set_option maxRecDepth 200000",
           "@[expose] def "+guards+" : Selection := "+typ([n,kind,typ(tab(word)),typ(tab(digits(prior,n))),typ(weights),level,arr(found)]),
           "theorem "+guards+"_verified : selectionOK "+guards+"=true := by decide +kernel"]
    names=[]
    for key,declaration in pages:
        lines.extend([declaration,f"theorem {key}_done : complete {key}=true := by decide +kernel"])
        names.append(key)
    batch="group"+str(number)
    lines+=["@ [expose] def ".replace("@ [","@[")+batch+" : List Trial := "+arr(names),
            f"theorem {batch}_verified (t : Trial) (member : t∈{batch}) : complete t=true := by",
            f"  simp only [{batch},List.mem_cons,List.not_mem_nil,or_false] at member"]
    if names:
        lines+=["  rcases member with "+"|".join("rfl" for _ in names)]+["  · exact "+k+"_done" for k in names]
    lines+=["end "+ns,"#print axioms "+ns+"."+guards+"_verified","#print axioms "+ns+"."+batch+"_verified"]
    show(module,lines)
    manifest.append({"index":number,"root":root,"rare":rare,"kind":kind,"prior":prior,"module":module,"masks":len(found),"rows":cases})
assert len(manifest)==129 and sum(x["rows"] for x in manifest)==37633
(out/"red-spoke-rows.json").write_text(json.dumps(manifest,indent=2)+"\n")
