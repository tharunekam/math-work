"""Bind each of the 129 finite trial groups to its checked geometric anchor and obstruction family."""
from pathlib import Path
import hashlib
import json
import sys

here=Path(__file__).resolve().parent
cat,out=map(Path,sys.argv[1:3]);out.mkdir(exist_ok=True,parents=True)
def pinned(p,sha):
    b=p.read_bytes()
    assert hashlib.sha256(b).hexdigest()==sha
    return b.decode()
d=json.loads(pinned(here/"data.json","310ad5b0532f39e570eec8fc8d996662fa3298647dd01e289cb9deb51af34e8c"))
models={int(i):(int(n),w) for i,_,n,w in map(str.split,pinned(cat,"896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e").splitlines())}
def pack(s,b=5):return sum(int(c)*b**i for i,c in enumerate(s))
groups=[(0,g) for g in d["high_masks"]]+[(1,g) for g in d["partners"]]+[(2,g) for g in d["double_roots"]]
ns="Erdos132.NineProjectedFamilies"
index=[]
for j,(kind,g) in enumerate(groups):
    root,rare=g["id"],g["rare"]
    m,word=models[root];seen={}
    code=pack([3 if t==rare else seen.setdefault(t,len(seen)) for t in map(int,word)])
    masks=[((1<<row[0]) if kind==2 else row[0],row[1]) for row in g["masks"]]
    assert masks
    ids=sorted(set(a for _,a in masks))
    primary=f"trial{j}_0"
    select=f"masks{j}"
    family=f"family{j}"
    group=f"RedSpokeGroup{j}"
    witness=f"NineStarLinks{j}"
    name=f"NineProjectedFamily{j}"
    lines=["import NineProjectionGeometry","import "+group,"import "+witness,*["import AnchorAtlas"+str(a)+"Geometry" for a in ids],
           "namespace "+ns,"open Erdos132.PatternRestriction Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.Amalgamation",
           "open Erdos132.RedMask Erdos132.NineMaskEncoding Erdos132.NineExteriorGeometry Erdos132.NineProjectionGeometry",
           "open Erdos132.FiveColourRejection Erdos132.NineStarLink","set_option maxHeartbeats 0","set_option maxRecDepth 200000"]
    for aid in ids:
        t=next(i for i,(_,a) in enumerate(masks) if a==aid)
        ref=f"trial{j}_{t}"
        anchor=f"AnchorAtlas{aid}"
        lines += [f"private theorem rows{aid} : AllowedSpokes (sites ({aid}:Id)) (codes ({aid}:Id)) {ref}.rows := by",
            f"  rw [(by decide +kernel : sites ({aid}:Id)={anchor}.oldSize),",
            f"      (by decide +kernel : codes ({aid}:Id)={anchor}.oldCode),",
            f"      (by decide +kernel : {ref}.rows={anchor}.allowed)]",
            f"  exact {anchor}_physical"]
    lines += [f"theorem family{j}_candidate {{n : Nat}} {{d : Colouring n 5}} (real : Realizable d)",
        f"    (e : Embedding (board {m} {code}) d) (v : Fin n) (fresh : ∀i,e.site i≠v)",
        f"    (guarded : guard {select} (mask {m} (radial e v))=true) (c : Nat) (below : c<{5 if kind==1 else 1})",
        f"    (passes : qualifies {primary} (radial e v) c=true) : (radial e v,c)∈{family}.candidates := by",
        f"  have choices := included_mask {select} {select}_verified (mask {m} (radial e v)) (mask_bound {m} _) guarded",
        f"  simp only [{select},List.mem_cons,List.not_mem_nil,or_false] at choices",
        "  rcases choices with "+"|".join("h" for _ in masks)]
    for i,(_,aid) in enumerate(masks):
        trial=f"trial{j}_{i}"
        lines += [f"  · have subset : {trial}.keeps.all (fun p => decide (p∈{family}.candidates))=true := by decide +kernel",
            f"    have kept := viable real {trial} ({aid}:Id) (by decide +kernel) e v fresh h.symm",
            f"      (by decide +kernel) rows{aid} {trial}_done c below passes",
            "    exact of_decide_eq_true (List.all_eq_true.mp subset _ kept)"]
    lines += [f"theorem family{j}_survivor {{n : Nat}} {{d : Colouring n 5}} (real : Realizable d)",
        f"    (e : Embedding (board {m} {code}) d) (v : Fin n) (fresh : ∀i,e.site i≠v)",
        f"    (guarded : guard {select} (mask {m} (radial e v))=true) (c : Nat) (below : c<{5 if kind==1 else 1})",
        f"    (passes : qualifies {primary} (radial e v) c=true)",
        f"    (drawn : Realizable (table (shape {family} (radial e v) c))) : radial e v∈{family}.live :=",
        f"  valid_transition {family} (by decide) fit{j} coverage{j} _ _",
        f"    (family{j}_candidate real e v fresh guarded c below passes) drawn",
        "end "+ns,f"#print axioms {ns}.family{j}_candidate",f"#print axioms {ns}.family{j}_survivor"]
    end=lines[-3:]
    lines=lines[:-3]
    if kind!=1:
        lines += [f"theorem family{j}_physical {{n : Nat}} {{d : Colouring n 5}} (real : Realizable d)",
            f"    (e : Embedding (board {m} {code}) d) (v : Fin n) (fresh : ∀i,e.site i≠v)",
            f"    (guarded : guard {select} (mask {m} (radial e v))=true)",
            f"    (passes : qualifies {primary} (radial e v) 0=true) : radial e v∈{family}.live :=",
            f"  family{j}_survivor real e v fresh guarded 0 (by decide) passes",
            "    (restrict_realization (oneEmbedding e v fresh) real)"]
    else:
        prior=g["high"]
        lines += [f"theorem family{j}_physical {{n : Nat}} {{d : Colouring n 5}} (real : Realizable d)",
            f"    (e : Embedding (board {m} {code}) d) (x y : Fin n)",
            "    (xf : ∀i,e.site i≠x) (yf : ∀i,e.site i≠y) (xy : x≠y)",
            f"    (first : radial e x={prior}) (guarded : guard {select} (mask {m} (radial e y))=true)",
            f"    (passes : qualifies {primary} (radial e y) (inverseHue e (label d x y)).val=true) : False := by",
            "  have drawn := two_realizable real e x y xf yf xy",
            "  rw [first] at drawn",
            f"  have absent := family{j}_survivor real e y yf guarded _ (inverseHue e (label d x y)).isLt passes drawn",
            "  exact List.not_mem_nil absent"]
    lines+=end+[f"#print axioms {ns}.family{j}_physical"]
    (out/(name+".lean")).write_text("\n".join(lines)+"\n",encoding="utf-8")
    index.append({"group":j,"root":root,"rare":rare,"kind":kind,"module":name,"anchors":ids,"masks":len(masks)})
assert len(index)==129 and sum(q["masks"] for q in index)==2049
(out/"projected-families.json").write_text(json.dumps(index,indent=2)+"\n")
