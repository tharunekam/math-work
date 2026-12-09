"""Generate compact natural-number fields and four independent Lean check shards.

The generated files are PackedValues.lean and TransferRows0.lean through
TransferRows3.lean. TransferOps.lean, TransferCertificate.lean and WordCount.lean
contain the hand-written proofs and are preserved unchanged.

Each local kernel decision concerns four of 370 coordinates. The numerical
checker reads at most 14 arcs per coordinate. The separate generic WordCount
proof checks the packed arc multiset against the actual alphabet transitions.
"""
from pathlib import Path
from transfer import graph, pull


def pack(values,width):
    assert all(0 <= x < (1<<width) for x in values)
    return sum(x << (width*i) for i,x in enumerate(values))


def table(f,name,vectors):
    f.write(f"def {name} : Array (Array Nat) := #[\n")
    f.write(",\n".join("  #["+",".join(hex(pack(xs[k:k+16],20)) for k in range(0,len(xs),16))+"]" for xs in vectors))
    f.write("\n]\n\n")


def main():
    dest=Path(__file__).parent/"lean"
    states,edges,a=graph()
    with (dest/"PackedValues.lean").open("w") as f:
        f.write("import Mathlib\n\nnamespace OeisA271648.Transfer\n\n")
        vals=[len(row)+(pack([j+512*c for j,c in row],14)<<4) for row in edges]
        f.write("/-- Low four bits give the outdegree; each subsequent 14-bit field gives a\n9-bit destination and a 5-bit event multiplicity. -/\n")
        f.write("def packedRows : Array Nat := #[\n")
        f.write(",\n".join("  "+",".join(hex(x) for x in vals[k:k+12]) for k in range(0,len(vals),12)))
        f.write("\n]\n\n")
        layers=[];jets=[];halves=[]
        v=list(map(int,a))
        for k in range(8):
            layers.append(v)
            if k<7:v=pull(edges,v)
        for k in range(8):
            jets.append(v)
            half=pull(edges,v);halves.append(half)
            v=[y-x for x,y in zip(v,pull(edges,half))]
        f.write("/-- Each block packs 16 consecutive nonnegative integer coordinates in 20-bit fields. -/\n")
        table(f,"layerBits",layers);table(f,"jetBits",jets);table(f,"halfBits",halves)
        f.write("end OeisA271648.Transfer\n")
    for grp in range(4):
        s=["import TransferOps","", "namespace OeisA271648.Transfer","",
           "set_option Elab.async false","set_option maxRecDepth 16000","set_option maxHeartbeats 0","","/- Each decision checks four coordinates, independently in the kernel. -/"]
        for a in range(24):
            s += [f"private theorem row{grp}_local{a:02d} : ∀ o : Fin 4, RowOK (blockState ({grp*24}+{a}) o) := by",
                  "  decide +kernel",""]
        s += [f"theorem checkedGroup{grp} (a : Fin 24) (o : Fin 4) : RowOK (blockState ({grp*24}+a.val) o) := by",
                "  fin_cases a"]
        s += [f"  · exact row{grp}_local{a:02d} o" for a in range(24)]
        s += ["","end OeisA271648.Transfer",""]
        (dest/f"TransferRows{grp}.lean").write_text("\n".join(s))


if __name__=="__main__":
    main()
