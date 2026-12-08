"""Emit exhaustive kernel reductions over all seven choices of all four sites."""
from pathlib import Path
import sys


def render(destination):
    destination.mkdir(parents=True,exist_ok=True)
    page_names=[]
    for shape in ("Hex","Hept"):
        for i in range(7):
            ident=f"ChordNorm{shape}{i}"
            page_names.append(ident)
            labels=[f"row{j}" for j in range(7)]
            source=["prelude","import CappedChordNorm","",f"namespace Erdos132.CappedChordNorm.{ident}",
                    "set_option maxRecDepth 100000","set_option maxHeartbeats 0","set_option Elab.async false",""]
            for j,label in enumerate(labels):
                source.extend([f"theorem {label} : ∀ k l : Fin 7, normTest .{shape.lower()} {i} {j} k.val l.val = true := by",
                               "  decide +kernel",""])
            source.extend([f"theorem checked : ∀ j k l : Fin 7, normTest .{shape.lower()} {i} j.val k.val l.val = true :=",
                           "  all_fin7 "+" ".join(labels),"",f"end Erdos132.CappedChordNorm.{ident}",
                           f"#print axioms Erdos132.CappedChordNorm.{ident}.checked",""])
            (destination/(ident+".lean")).write_bytes("\n".join(source).encode())
    final=["prelude",*("import "+name for name in page_names),"","namespace Erdos132.CappedChordNorm","",
           "theorem all_norms (c : CappedSparseRows.Shape) : ∀ i j k l : Fin 7, normTest c i.val j.val k.val l.val = true := by",
           "  cases c with"]
    for shape in ("Hex","Hept"):
        parts=" ".join(f"ChordNorm{shape}{i}.checked" for i in range(7))
        final.append(f"  | {shape.lower()} => exact all_fin7 {parts}")
    final.extend(["","end Erdos132.CappedChordNorm","#print axioms Erdos132.CappedChordNorm.all_norms",""])
    (destination/"CappedChordNormArchive.lean").write_bytes("\n".join(final).encode())
    return page_names


if __name__=="__main__":
    render(Path(sys.argv[1]))
