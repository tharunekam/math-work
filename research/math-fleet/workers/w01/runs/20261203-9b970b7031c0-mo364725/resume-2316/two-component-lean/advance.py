"""Emit the finite case split for all masks and all annihilator checks."""
from pathlib import Path
import re
folder = Path(__file__).parent
ns = "namespace W01MO364725.TwoComponent\n"
end = "\nend W01MO364725.TwoComponent\n"
opts = "set_option maxRecDepth 200000\nset_option maxHeartbeats 0\n"
def save(name, imports, body):
    (folder/(name + ".lean")).write_text("".join("import " + m + "\n" for m in imports) + ns + opts + body + end)
bymask = [int(m) for m in re.findall(r"  \| (\d+) => \(", (folder/"DuoData.lean").read_text())]
expected = sum(1 << m for m in bymask+[1930])
assert len(bymask)==332
save("FiniteData", ["DuoData"], f"def expected : Nat := {expected}\n" +
    """def maskCheck (m : Nat) : Bool :=
  (candidate m == expected.testBit m) && (!expected.testBit m || m == survivor || witnessOK m)
def badRow (i : Nat) : Bool := patterns.toList.all (badOK i)
""")
for block in range(8):
    s = ""
    for q in range(8*block, 8*block+8):
        s += f"theorem masks{q} : ∀ r : Fin 64, maskCheck ({q*64} + r.val) = true := by decide +kernel\n"
    save(f"Masks{block}", ["FiniteData"], s)
for block in range(4):
    s = ""
    for i in range(15*block,min(15*block+15,58)):
        s += f"theorem row{i} : badRow {i} = true := by decide +kernel\n"
    save(f"Rows{block}",["FiniteData"], s)
s = """
theorem all_blocks (q r : Fin 64) : maskCheck (q.val * 64 + r.val) = true := by
  fin_cases q
""" + "".join(f"  · exact masks{i} r\n" for i in range(64)) + """
theorem all_maskChecks (m : Nat) (hm : m < 4096) : maskCheck m = true := by
  let q : Fin 64 := ⟨m / 64, by omega⟩
  let r : Fin 64 := ⟨m % 64, by omega⟩
  have he : m = q.val * 64 + r.val := by dsimp [q,r]; omega
  rw [he]
  exact all_blocks q r

theorem all_masks (m : Nat) (hm : m < 4096) : maskOK m = true := by
  have h := all_maskChecks m hm
  simp only [maskCheck, Bool.and_eq_true, beq_iff_eq] at h
  simpa only [maskOK, h.1] using h.2

theorem all_rows (i : Fin 58) : badRow i = true := by
  fin_cases i
""" + "".join(f"  · exact row{i}\n" for i in range(58)) + """
theorem all_patterns_bad (i : Nat) (hi : i < weights.size) (t : List Int) (ht : t ∈ patterns.toList) :
    badOK i t = true := by
  have hn : weights.size = 58 := by decide
  exact List.all_eq_true.mp (all_rows ⟨i, hn ▸ hi⟩) _ ht

theorem candidate_count : ((List.range 4096).filter candidate).length = 333 := by
  have hf : (List.range 4096).filter candidate = (List.range 4096).filter (expected.testBit ·) := by
    apply List.filter_congr
    intro m hm
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (all_maskChecks m (List.mem_range.mp hm))).1
  rw [hf]
  decide +kernel

#print axioms all_maskChecks
#print axioms all_masks
#print axioms all_rows
#print axioms all_patterns_bad
#print axioms candidate_count
"""
save("Certificates", [f"Masks{i}" for i in range(8)]+[f"Rows{i}" for i in range(4)], s)
