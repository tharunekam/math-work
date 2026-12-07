"""Emit the complete geometric induction from already-checked finite block theorems."""
import hashlib
import itertools
import json
from pathlib import Path
import sys

src=Path(__file__).resolve().parent
cat,out=map(Path,sys.argv[1:3])
out.mkdir(parents=True,exist_ok=True)
def pinned(p,d):
    data=p.read_bytes()
    assert hashlib.sha256(data).hexdigest()==d
    return data.decode()
raw=pinned(cat,"896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e")
models={int(i):(f,int(n),w) for i,f,n,w in map(str.split,raw.splitlines())}
models.update({6000:("K",3,"000"),6001:("K",3,"001"),6002:("K",3,"012")})
levels=json.loads(pinned(src/"amalgamation.json","5352ed624e19b9ece00300c092919dd3892dd72d671326090cb87659763522ad"))
hashes={"3":"734965ba5d5a1a85a5ad32f9b9164721d014cfaa7f408fdf0088d2f8dc5d5e94","4":"8dfb3cf78a09bf37f149e1dbf7501a37ca29924c2bf96a90b2b74bf801d51922","5":"f70652e87397a88640942c3e4119de98de6327add3f04ae2de95465d10adcba9","6":"bbadab2d7da3583e6665616dbda7f4d2a50b702d5a62c2453cf1c8f6c8974110","7":"91a5428303395a36e0e37ccd483136063a332c13ff0391dfd274325973936449","8":"a0bb963f90449885e87355c2d0782669d0f34f9e600b7f2bba0371b9e5b00eb8"}
anchors={int(m):json.loads(pinned(src/"anchors"/("level"+m+".json"),h)) for m,h in hashes.items()}
supplement=len(sys.argv)>3
if supplement:
    extra=Path(sys.argv[3])
    manifest=json.loads(pinned(extra/"supplement-manifest.json","a0ce6e20292cfeede454918d117355e728567f9e0a0fd988dac990db30591679"))
    for page in manifest["pages"]:
        level=page["order"]
        block=json.loads(pinned(extra/page["name"],page["sha256"]))
        assert set(block).isdisjoint(anchors[level])
        anchors[level].update(block)
def pack(w):
    return sum(int(c)*4**j for j,c in enumerate(w))
def cert(s,h):
    return sum(v<<(16+4*j) for j,v in enumerate(s))+sum(v<<(52+2*j) for j,v in enumerate(h))
ns="Erdos132.Amalgamation"
def store(name,lines):
    (out/(name+".lean")).write_text("\n".join(lines)+"\n",encoding="utf-8")
geometry=[]
def emit(mode,uid,n,aid,record):
    anchor=mode=="Anchor"
    b=mode+"Atlas"+str(uid)
    output=b+"Geometry"
    parents=record.get("predecessor") if anchor else record
    if parents:
        lower=parents["anchor"]
        lowerCode=pack(models[lower][2])
        prior="AnchorAtlas"+str(lower)
        previous=prior+".allowed"
        proven=prior+"_physical"
        omit=parents["sites"][-1] if anchor else n-1
        p=["import "+prior+"Geometry"]
    else:
        lowerCode=0
        previous="(List.range (4^2))"
        proven="(all_spokes 2 0)"
        omit=2
        p=[]
    lines=["import "+b,"import AmalgamationTransport",*p,"namespace "+ns,
           "open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.PatternRestriction",
           "set_option maxHeartbeats 0","set_option maxRecDepth 100000"]
    if parents:
        witness=b+("_chart0" if anchor else "_chart1")
    else:
        witness=f"(by decide +kernel : Valid 2 3 (by decide) 0 {pack(models[uid][2])} {cert([0,1],[0,1,2,3])})"
    lines += [f"private def baseMap : Embedding (packed {n-1} {lowerCode}) (packed {b}.oldSize {b}.oldCode) :=",
              "  embeddingOfValid "+witness,
              f"private theorem inputs (r : Fin {b}.oldSize → Fin 4)",
              f"    (actual : Realizable (addRow (packed {b}.oldSize {b}.oldCode) r)) : Inputs {b} r :=",
              f"  inputs_from_anchor {b} baseMap (by decide) ({omit} : Fin {b}.oldSize)",
              "    (by decide +kernel) (by decide +kernel) (by decide +kernel)",
              f"    {previous} (by decide +kernel) {proven} r actual"]
    if anchor:
        lines += [f"theorem {b}_physical : AllowedSpokes {b}.oldSize {b}.oldCode {b}.allowed := by",
                  "  intro r actual",
                  f"  exact anchor_output {b} rfl {b}_layout {b}_verified r actual (inputs r actual)"]
    else:
        lines += [f"private theorem normalized (r : Fin {b}.oldSize→Fin 4)",
                  f"    (h : Realizable (addRow (packed {b}.oldSize {b}.oldCode) r)) :",
                  f"    HasRepresentative Kept (addRow (packed {b}.oldSize {b}.oldCode) r) :=",
                  f"  terminal_output {b} rfl {b}_layout {b}_verified r h (inputs r h)",
                  f"theorem {b}_physical (r : Fin {n} → Fin 4)",
                  f"    (h : Realizable (addRow (packed {n} (codes ({uid} : Id))) r)) :",
                  f"    HasRepresentative Kept (addRow (packed {n} (codes ({uid} : Id))) r) := by",
                  f"  have code : codes ({uid} : Id)={pack(models[uid][2])} := by decide +kernel",
                  "  rw [code] at h ⊢",
                  f"  exact original_order (embeddingOfValid {b}_chart0) normalized r h"]
    lines+=["end "+ns,"#print axioms "+ns+"."+b+"_physical"]
    store(output,lines)
    geometry.append(output)
for m,entries in anchors.items():
    for k,r in entries.items():
        emit("Anchor",int(k),m,None,r)
for k,l in levels.items():
    order=int(k)
    for id0,rec in l["one_deletion"]["charts"].items():
        emit("Terminal",int(id0),order-1,rec["anchor"],rec)
first=["import DenseSixRetained","import AmalgamationTransport","namespace "+ns,
       "open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.PatternRestriction",
       "set_option maxHeartbeats 0","set_option maxRecDepth 100000",
       "private theorem six_status : ∀ j : Id, 5359≤j.val → j.val≤5469 → sites j=6 ∧ kept j=true := by decide +kernel",
       "theorem six_classified (d : Colouring 6 4) (actual : Realizable d) : HasRepresentative Kept d := by",
       "  obtain ⟨j,lo,hi,embed⟩ := Erdos132.DenseSixRetained.physical d actual",
       "  obtain ⟨order,tag⟩ := six_status j lo hi",
       "  exact ⟨codes j,⟨j,order,rfl,tag⟩,embed⟩",
       "end "+ns,"#print axioms "+ns+".six_classified"]
store("AmalgamationLevel6",first)
geometry.append("AmalgamationLevel6")
decl={6:"six",7:"seven",8:"eight",9:"nine",10:"ten"}
for n in range(7,11):
    ids=levels[str(n)]["face_roots"]
    outcomes=sorted(id for id,(tag,size,_) in models.items() if tag=="K" and size==n)
    lines=[f"import AmalgamationLevel{n-1}",*["import TerminalAtlas"+str(i)+"Geometry" for i in ids],
           "namespace "+ns,"open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.PatternRestriction",
           "set_option maxHeartbeats 0","set_option maxRecDepth 100000",
           "private def parents : List Id := ["+",".join(map(str,ids))+"]",
           f"private theorem exhaust : ∀ i : Id, sites i={n-1} → kept i=true → i∈parents := by decide +kernel",
           f"theorem {decl[n]}_classified (d : Colouring {n} 4) (actual : Realizable d) : HasRepresentative Kept d := by",
           f"  apply step {decl[n-1]}_classified _ d actual",
           "  intro code membership r realization",
           "  obtain ⟨j,size,same,tag⟩ := membership",
           "  subst code",
           "  have options := exhaust j size tag",
           "  simp only [parents,List.mem_cons,List.not_mem_nil,or_false] at options",
           "  rcases options with "+"|".join("rfl" for _ in ids)]
    lines += [f"  · exact TerminalAtlas{i}_physical r realization" for i in ids]
    if outcomes:
        lo,hi=min(outcomes),max(outcomes)
        lines += [f"private theorem bounds : ∀ j : Id, sites j={n} → kept j=true → {lo}≤j.val ∧ j.val≤{hi} := by decide +kernel",
                 f"theorem {decl[n]}_models (d : Colouring {n} 4) (h : Realizable d) :",
                 f"    ∃ j : Id, {lo}≤j.val ∧ j.val≤{hi} ∧ Nonempty (Embedding (packed {n} (codes j)) d) := by",
                 f"  obtain ⟨code,⟨j,size,eq,tag⟩,e⟩ := {decl[n]}_classified d h",
                 "  obtain ⟨lower,upper⟩ := bounds j size tag",
                 "  exact ⟨j,lower,upper,eq.symm ▸ e⟩"]
    else:
        lines+=["private theorem absent : ∀ j : Id, sites j≠10 := by decide +kernel",
                "theorem ten_impossible (d : Colouring 10 4) : ¬ Realizable d := by",
                "  intro h","  obtain ⟨_,⟨j,size,_,_⟩,_⟩ := ten_classified d h","  exact absent j size"]
    lines+=["end "+ns,"#print axioms "+ns+"."+decl[n]+"_classified",
            "#print axioms "+ns+"."+decl[n]+("_models" if outcomes else "_impossible")]
    name="AmalgamationLevel"+str(n)
    store(name,lines)
    geometry.append(name)
(out/"geometry-order.json").write_text(json.dumps(geometry,indent=2)+"\n")
