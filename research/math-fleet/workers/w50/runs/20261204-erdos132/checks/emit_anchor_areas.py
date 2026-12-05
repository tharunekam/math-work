"""Emit real-polynomial nonvanishing theorems with independently checked identities."""
import argparse
import json
from fractions import Fraction
from pathlib import Path


def coefficient(c):
    x = Fraction(c)
    return f"({x.numerator}:ℝ)" if x.denominator == 1 else f"(({x.numerator}:ℝ)/{x.denominator})"


def polynomial(p):
    terms = []
    for i, c in enumerate(p):
        if Fraction(c) != 0:
            terms.append(coefficient(c) + ("" if i == 0 else "*x" if i == 1 else f"*x^{i}"))
    return "(" + ("+".join(terms) if terms else "(0:ℝ)") + ")"


def emit(records, dest):
    if len(records) != 322:
        raise ValueError("expected 322 distinct area tests")
    dest.mkdir(parents=True, exist_ok=True)
    blocks = []
    for lo in range(0, len(records), 16):
        module = f"AnchorAreaBlock{lo//16:02d}"
        blocks.append(module)
        lines = ["import AnchorAreaCore", "", "namespace Erdos132.AnchorArea", "namespace " + module,
                 "set_option maxHeartbeats 5000000", "set_option maxRecDepth 16000", ""]
        entries = []
        for idx in range(lo, min(lo + 16, len(records))):
            mod, a, b, c, inv, corr = map(polynomial, records[idx])
            name = f"model{idx}"
            entries.append(name)
            fun = lambda p: "(fun x => " + p + ")" if "x" in p else "(fun _ => " + p + ")"
            lines.extend([f"noncomputable def {name} : Model := ⟨" +
                          ",".join(map(fun, (mod,a,b,c)))+"⟩",
                          f"theorem good{idx} : Good {name} := by",
                          "  intro x root",
                          f"  change {mod}=0 at root",
                          f"  change polynomial {a} {b} {c} ≠ 0",
                          f"  apply bezout (inverse := {inv}) (correction := {corr}) root",
                          "  unfold polynomial",
                          "  ring", ""])
        lines.extend(["noncomputable def entries : List Model := ["+",".join(entries)+"]",
                      "theorem all_good {e : Model} (h : e∈entries) : Good e := by",
                      "  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h",
                      "  rcases h with "+"|".join(["rfl"]*len(entries))])
        for idx in range(lo, min(lo + 16, len(records))):
            lines.append(f"  · exact good{idx}")
        lines.extend(["end "+module, "end Erdos132.AnchorArea",
                      "#print axioms Erdos132.AnchorArea."+module+".all_good", ""])
        (dest/(module+".lean")).write_text("\n".join(lines))
    combined = ["import "+module for module in blocks]
    combined.extend(["", "namespace Erdos132.AnchorArea", "set_option maxRecDepth 16000",
                     "noncomputable def tables : List (List Model) := ["+
                     ",".join(b+".entries" for b in blocks)+"]",
                     "theorem certified {e : Model} (h : ∃ block∈tables, e∈block) : Good e := by",
                     "  obtain ⟨block,member,h⟩ := h",
                     "  simp only [tables,List.mem_cons,List.not_mem_nil,or_false] at member",
                     "  rcases member with "+"|".join(["rfl"]*len(blocks))])
    for module in blocks:
        combined.append("  · exact "+module+".all_good h")
    combined.extend(["end Erdos132.AnchorArea", "#print axioms Erdos132.AnchorArea.certified", ""])
    (dest/"AllAnchorAreas.lean").write_text("\n".join(combined))
    (dest/"blocks.txt").write_text("\n".join(blocks)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", type=Path)
    parser.add_argument("dest", type=Path)
    args = parser.parse_args()
    emit(json.loads(args.records.read_text()), args.dest)
