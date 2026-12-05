import SevenFiniteRows

namespace EricksonSevenFinite
open EricksonXorArithmetic

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def checkRow (i : Nat) : Bool :=
  let r := table[i]!
  let b₁ := bad.contains (i-1)
  let b₂ := bad.contains (i-2)
  decide (r.c = i) &&
    forbidden.all (fun m =>
      !(decide (m < i) && (!bad.contains (m-1) || b₁) && (!bad.contains (m-2) || b₂)) ||
        r.mask.testBit m)

private theorem all_rows : (List.range 208).all checkRow = true := by decide +kernel

/-- Every finite pair missed by the two XOR shifts admits a homogeneous coloring. -/
theorem finite_residual {c m : Nat} (bound : c < 208) (need : required c m = true) :
    ∃ w : Template, Fits w c m := by
  have row := List.all_eq_true.mp all_rows c (List.mem_range.mpr bound)
  change (decide (table[c]!.c = c) && _) = true at row
  simp only [Bool.and_eq_true] at row
  obtain ⟨eq,all⟩ := row
  have heq := of_decide_eq_true eq
  unfold required at need
  simp only [Bool.and_eq_true] at need
  have mem : m ∈ forbidden := List.contains_iff_mem.mp need.1.1.1
  have bit := List.all_eq_true.mp all m mem
  simp only [need.1.1.2,need.1.2,need.2,Bool.true_and,Bool.not_true,Bool.false_or] at bit
  simpa [heq] using table[c]!.proof m bit

#print axioms finite_residual
end EricksonSevenFinite
