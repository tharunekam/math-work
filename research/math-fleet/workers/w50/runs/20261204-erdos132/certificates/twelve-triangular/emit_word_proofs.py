"""Emit the six pages of Lean certificates from the checked reflection witnesses."""
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
OUT = HERE.parents[1] / "finite"
NAMESPACE = "Erdos132.ElevenAxialCharts"
PALETTE = [0, 1, 3, 4, 7, 9]

def position(z):
    if any(q != 1 for _,q in z):
        raise ValueError("nonintegral axial position")
    return f"({z[0][0]},{z[1][0]})"

def chart(row):
    idx, word = row["index"], row["word"]
    a,b,c = row["frame"]
    lines = [f"theorem chart{idx:02} (r : Realization {word}) : Framed r := by",
        f"  let m := Model.start r {a} {b} {c} (by decide +kernel)"]
    for vertex,coord,proof in [(a,"(0,0)","first"),(b,"(1,0)","second"),(c,"(0,1)","third")]:
        lines.append(f"  have p{vertex} : m.Loc {vertex} {coord} := m.{proof}")
    for step in row["steps"]:
        v,old=step["site"],step["mirror_of"]
        i,j=step["centres"]
        lines.append(f"  have p{v} : m.Loc {v} {position(step['coordinates'])} :=")
        lines.append(f"    m.reflect_at p{i} p{j} p{old} (by decide +kernel)")
    lines.extend(["  apply m.finish","  intro h","  fin_cases h"])
    for distance,(i,j) in zip(row["levels"],row["witness_edges"],strict=True):
        k=PALETTE.index(distance)
        lines.append(f"  · exact ⟨{k},m.seen_colour p{i} p{j} (by decide +kernel)⟩")
    return "\n".join(lines)

def main():
    packet = json.loads((HERE/"reflect-words.json").read_text())
    allrows = packet["charts"]
    rows = [r for r in allrows if not r.get("regular")]
    assert len(rows)==30
    for i in range(6):
        group=rows[5*i:5*i+5]
        s="import ElevenAxialCharts\n\nnamespace "+NAMESPACE+"\n\n"
        s+="\n\n".join(chart(row) for row in group)
        s+="\n\nend "+NAMESPACE+"\n"
        s+="".join(f"#print axioms {NAMESPACE}.chart{r['index']:02}\n" for r in group)
        (OUT/f"ElevenAxialPage{i}.lean").write_text(s)
    s="".join(f"import ElevenAxialPage{i}\n" for i in range(6))
    s+="import ElevenCappedCatalogue\n\nnamespace "+NAMESPACE+"\n"
    s+="open Erdos132.ElevenCappedCatalogue (words regularWord)\n\n"
    s+="/-- Each of the 31 deletion words is the regular word or forces a triangular frame. -/\n"
    s+="theorem word_types {w : Nat} (listed : w∈words) (r : Realization w) : w=regularWord ∨ Framed r := by\n"
    s+="  simp only [words,List.mem_cons,List.not_mem_nil,or_false] at listed\n"
    s+="  rcases listed with "+" | ".join("rfl" for _ in allrows)+"\n"
    for row in allrows:
        if row.get("regular"):
            s+="  · exact Or.inl (by decide +kernel)\n"
        else:
            s+=f"  · exact Or.inr (chart{row['index']:02} r)\n"
    s+="\nend "+NAMESPACE+"\n#print axioms "+NAMESPACE+".word_types\n"
    (OUT/"ElevenAxialWordForms.lean").write_text(s)

if __name__=="__main__":
    main()
