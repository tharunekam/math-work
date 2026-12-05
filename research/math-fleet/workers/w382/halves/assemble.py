"""Assemble disjoint certified groups and identify their union with the public mask list."""

def balanced(xs,operator):
    if len(xs)==1:return xs[0]
    n=len(xs)//2
    a,b=balanced(xs[:n],operator),balanced(xs[n:],operator)
    return f"({a} ++ {b})" if operator=="append" else f"(union {a} {b})"


def render(names,out,root,masks=None):
    assert names
    ns="Erdos142Interval90.AdjacentHalves."+root
    lines=["import "+n for n in names]
    if masks is not None:lines.append("import AdjacentBank")
    lines+=["",f"namespace {ns}","open FourTermInterval FourTermInterval.Extrema",
            "set_option maxRecDepth 65536","set_option maxHeartbeats 0","",
            "def words : List Nat :=","  "+balanced([n+".words" for n in names],"append"),
            "theorem family : Family words :=","  "+balanced([n+".family" for n in names],"union")]
    if masks is not None:
        lines+=[f"def catalogue : List Nat := {masks}",
                "theorem aligned : words = catalogue := by decide +kernel",
                "theorem upper {s : Nat → Bool} (free : Free s 90) (member : mask s 0 45 ∈ catalogue) :",
                "    count s 0 90 ≤ 40 := by",
                "  rw [←aligned] at member","  exact family bounds_sound free member",
                "#print axioms upper"]
    lines+=["#print axioms family",f"end {ns}",""]
    (out/(root+".lean")).write_text("\n".join(lines))
