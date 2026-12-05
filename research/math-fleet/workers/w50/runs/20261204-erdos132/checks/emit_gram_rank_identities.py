"""Generate ordinary Lean identities for 379 Gram residuals and 65 nonzero determinants."""
import argparse
import json
from pathlib import Path
from emit_anchor_areas import coefficient, polynomial


def function(expr):
    return "(fun x => "+expr+")" if "x" in expr else "(fun _ => "+expr+")"


def emit(source,frames_path,dest):
    residuals=json.loads((source/"gram-identities.json").read_text())
    frames=json.loads(frames_path.read_text())["frames"]
    if len(residuals)!=379 or len(frames)!=65:
        raise ValueError("unexpected certificate count")
    rows=[(True,row) for row in residuals]+[(False,row) for row in frames]
    emit_tables(rows, dest)


def emit_tables(rows, dest, label_mode=False):
    prefix = "LabelSeparationBlock" if label_mode else "GramIdentityBlock"
    tables = "labelTables" if label_mode else "tables"
    theorem = "labels_certified" if label_mode else "certified"
    target = "AllLabelSeparations" if label_mode else "AllGramIdentities"
    dest.mkdir(parents=True,exist_ok=True)
    blocks=[]
    for lo in range(0,len(rows),16):
        group=rows[lo:lo+16]
        mod=f"{prefix}{lo//16:02d}"
        blocks.append(mod)
        out=["import GramIdentityCore","namespace Erdos132.GramIdentities","namespace "+mod,
             "set_option maxHeartbeats 5000000","set_option maxRecDepth 16000",""]
        names=[]
        for idx,(vanish,r) in enumerate(group,lo):
            f=polynomial(r["F"])
            p=polynomial(r["P" if vanish else "H"])
            name="entry"+str(idx)
            names.append(name)
            zero="true" if vanish else "false"
            out += [f"noncomputable def {name} : Test := ⟨{function(f)},{function(p)},{zero}⟩",
                    f"theorem ok{idx} : Good {name} := by","  intro x root",
                    f"  change {f}=0 at root",
                    f"  change {p}"+("=0" if vanish else "≠0")]
            if vanish:
                mult=coefficient(r["multiplier"]);quot=polynomial(r["Q"])
                out += [f"  apply at_root (multiplier:={mult}) (quotient:={quot}) (by norm_num) root",
                        "  ring",""]
            else:
                inv,corr=polynomial(r["U"]),polynomial(r["V"])
                out += [f"  apply Erdos132.AnchorArea.bezout (inverse:={inv}) (correction:={corr}) root",
                        "  ring",""]
        out += ["noncomputable def entries : List Test := ["+",".join(names)+"]",
                "theorem valid {e : Test} (mem : e∈entries) : Good e := by",
                "  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at mem",
                "  rcases mem with "+"|".join("rfl" for _ in names)]
        out += ["  · exact ok"+str(idx) for idx in range(lo,lo+len(names))]
        out += ["end "+mod,"end Erdos132.GramIdentities","#print axioms Erdos132.GramIdentities."+mod+".valid",""]
        (dest/(mod+".lean")).write_text("\n".join(out))
    out=["import "+mod for mod in blocks]+["namespace Erdos132.GramIdentities",
          f"noncomputable def {tables} : List (List Test) := ["+",".join(mod+".entries" for mod in blocks)+"]",
          "theorem "+theorem+" {e : Test} (mem : ∃ b∈"+tables+", e∈b) : Good e := by",
          "  obtain ⟨b,hb,he⟩ := mem",
          f"  simp only [{tables},List.mem_cons,List.not_mem_nil,or_false] at hb",
          "  rcases hb with "+"|".join("rfl" for _ in blocks)]
    out += ["  · exact "+m+".valid he" for m in blocks]
    out += ["end Erdos132.GramIdentities","#print axioms Erdos132.GramIdentities."+theorem,""]
    (dest/(target+".lean")).write_text("\n".join(out))
    (dest/"blocks.txt").write_text("\n".join(blocks)+"\n")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("frames",type=Path)
    parser.add_argument("dest",type=Path)
    args=parser.parse_args()
    emit(args.source,args.frames,args.dest)
