"""Emit the geometric contradiction for every one of the 66 marked seven-site charts."""
import hashlib
import json
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
cat,out=map(Path,sys.argv[1:3]);out.mkdir(exist_ok=True,parents=True)
def pinned(p,h):
    b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h
    return b.decode()
models={int(i):w for i,_,_,w in map(str.split,pinned(cat,"896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e").splitlines())}
d=json.loads(pinned(here/"data.json","310ad5b0532f39e570eec8fc8d996662fa3298647dd01e289cb9deb51af34e8c"))
ns="Erdos132.NineClosedSeven"
index=[]
for g,row in enumerate(d["high_masks"]):
    rid,mark=row["id"],row["rare"]
    seen={}
    digits=[3 if t==mark else seen.setdefault(t,len(seen)) for t in map(int,models[rid])]
    code=sum(v*5**i for i,v in enumerate(digits))
    partners=[(66+i,p["high"]) for i,p in enumerate(d["partners"]) if (p["id"],p["rare"])==(rid,mark)]
    assert {v for _,v in partners}==set(row["prior"])
    root=f"oldCounts 7 {code}"
    ws=f"masks{g}.weights"
    x="(radialProfile 7 (radial e x))";y="(radialProfile 7 (radial e y))"
    tail="(inverseHue e (label d x y)).val"
    E=f"(e : Embedding (board 7 {code}) d)"
    lines=["import NineActiveGuards",*[f"import NineProjectedFamily{i}" for i in [g]+[j for j,_ in partners]],
       "namespace "+ns,"open Erdos132.PatternRestriction Erdos132.NineExteriorGeometry Erdos132.FiveColourRejection",
       "open Erdos132.RedMask Erdos132.NinePhysicalTally Erdos132.NinePhysicalWeights Erdos132.NineActiveGuards",
       "open Erdos132.NineMaskEncoding Erdos132.NineProjectedFamilies Erdos132.NineStarLink",
       "set_option maxRecDepth 200000","set_option maxHeartbeats 0",
       f"private theorem side {{d : Colouring 9 5}} (real : Realizable d) {E} (x y : Fin 9)",
       "    (xf : ∀i,e.site i≠x) (yf : ∀i,e.site i≠y) (xy : x≠y)",
       f"    (hrow : Heavy ({root}) {x} {ws}) (hmask : MaskHeavy ({root}) {x} {ws})",
       f"    (pmask : MaskPartner ({root}) {x} {y}) (prow : Passing ({root}) {y} {x} {tail}) : False := by",
       f"  have guard0 : guard masks{g} (mask 7 (radial e x))=true := by",
       f"    apply high_mask _ _ rfl rfl (by decide +kernel)",
       f"    rw [(by decide +kernel : masks{g}.old={root})]",
       "    exact hmask",
       f"  have pass0 : qualifies trial{g}_0 (radial e x) 0=true := by",
       "    apply high_row _ _ rfl rfl (by decide +kernel)",
       f"    rw [(by decide +kernel : trial{g}_0.old={root})]",
       "    exact hrow",
       f"  have choice := family{g}_physical real e x xf guard0 pass0"]
    if not partners:
        lines+=["  exact List.not_mem_nil choice"]
    else:
        lines+=[f"  simp only [family{g},List.mem_cons,List.not_mem_nil,or_false] at choice",
           "  rcases choice with "+"|".join("first" for _ in partners)]
        for j,w in partners:
            lines += [f"  · apply family{j}_physical real e x y xf yf xy first",
                "    · apply partner_mask _ _ rfl rfl",
                f"      rw [(by decide +kernel : masks{j}.old={root}),",
                f"          (by decide +kernel : masks{j}.first=radialProfile 7 {w}),←first]",
                "      exact pmask",
                "    · apply partner_row _ _ _ rfl rfl",
                f"      rw [(by decide +kernel : trial{j}_0.old={root}),",
                f"          (by decide +kernel : trial{j}_0.first=radialProfile 7 {w}),←first]",
                "      exact prow"]
    lines += [f"theorem impossible{g} {{d : Colouring 9 5}} (real : Realizable d) {E}",
         "    (big : ∀a : Fin 5,a.val<3 → 10≤pairCount d (e.colour a))",
         "    (few : pairCount d (e.colour 3)+pairCount d (e.colour 4)≤6)",
         "    (blue : 0<pairCount d (e.colour 3)) (red : 0<pairCount d (e.colour 4)) : False := by",
         "  obtain ⟨rem,fresh,_⟩ := exterior_sites (k:=2) e.site (by decide)",
         "  let x := rem 0","  let y := rem 1","  have xy : x≠y := rem.injective.ne (by decide)",
         f"  obtain ⟨pass,flip,choose⟩ := choose_physical e x y (fun i => fresh i 0) (fun i => fresh i 1) xy {ws} big few blue red",
         "  rcases choose with ⟨h,b,p⟩|⟨h,b,p⟩",
         "  · exact side real e x y (fun i => fresh i 0) (fun i => fresh i 1) xy h b p flip",
         "  · have same : label d y x=label d x y := by simp only [label,min_comm y x,max_comm y x]",
         "    apply side real e y x (fun i => fresh i 1) (fun i => fresh i 0) xy.symm h b p",
         "    simpa only [same] using pass","end "+ns,f"#print axioms {ns}.impossible{g}"]
    name=f"NineClosedSeven{g}"
    (out/(name+".lean")).write_text("\n".join(lines)+"\n",encoding="utf-8")
    index.append({"module":name,"group":g,"root":rid,"mark":mark,"word":code,"partners":partners})
assert len(index)==66 and sum(len(z["partners"]) for z in index)==29
(out/"closed-seven.json").write_text(json.dumps(index,indent=2)+"\n")

ns="Erdos132.NineClosedSeven"
words=[g["word"] for g in index]
lines=["import MarkedFourRoots",*[f"import NineClosedSeven{i}" for i in range(66)],"namespace "+ns,
       "open Erdos132.PatternRestriction Erdos132.FiveColourRejection Erdos132.NineExteriorGeometry Erdos132.MarkedFourRoots",
       "set_option maxRecDepth 200000","set_option maxHeartbeats 0",
       "def RuledOut (w : Nat) : Prop := ∀ {d : Colouring 9 5},Realizable d → ∀ e : Embedding (board 7 w) d,",
       "  (∀a : Fin 5,a.val<3 → 10≤pairCount d (e.colour a)) →",
       "  pairCount d (e.colour 3)+pairCount d (e.colour 4)≤6 →",
       "  0<pairCount d (e.colour 3) → 0<pairCount d (e.colour 4) → False",
       "@[expose] def words : List Nat := ["+",".join(map(str,words))+"]",
       "private theorem archived : high.map (fun r => r.original.word)=words := by decide +kernel",
       "theorem all (w : Nat) (mem : w∈words) : RuledOut w := by",
       "  simp only [words,List.mem_cons,List.not_mem_nil,or_false] at mem",
       "  rcases mem with "+"|".join("rfl" for _ in index),*["  · exact @impossible"+str(i) for i in range(66)],
       "theorem marked (r : Root) (member : r∈high) : RuledOut r.original.word := by",
       "  apply all","  rw [←archived]","  exact List.mem_map.mpr ⟨r,member,rfl⟩",
       "end "+ns,"#print axioms "+ns+".all","#print axioms "+ns+".marked"]
(out/"NineClosedSevenAll.lean").write_text("\n".join(lines)+"\n",encoding="utf-8")
