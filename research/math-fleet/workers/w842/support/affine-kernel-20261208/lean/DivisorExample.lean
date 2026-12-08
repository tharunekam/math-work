import FullDivisor

namespace Erickson.AffineDivisor

-- Splitting [0,1294] into small blocks keeps kernel evaluation shallow.
private def validBlock (k : Nat) : Bool :=
  (List.range 37).all fun j =>
    let x := 37*k+j
    decide (1349644 % x ≠ 0 ∨ x ≤ 4)

private theorem checkedBlocks : ∀ k : Fin 35, validBlock k = true := by decide

theorem max_divisor_example (x : Nat) (bound : x ≤ 1294) (dvd : x ∣ 1349644) : x ≤ 4 := by
  have block := checkedBlocks ⟨x/37, by omega⟩
  have entry := List.all_eq_true.mp block (x%37) (List.mem_range.mpr (by omega))
  have combine : 37*(x/37)+x%37 = x := by omega
  simp only [combine, decide_eq_true_eq] at entry
  exact entry.resolve_left (fun ne => ne (Nat.mod_eq_zero_of_dvd dvd))

/-- For every target in this 1,040-integer interval, the same table entry
produces a private-cross and direction palette with gap 405,000,000. -/
theorem example_interval {m : Nat} (lo : 1349646 ≤ m) (hi : m ≤ 1350685) :
    ∃ b r : Nat, 1039 < b ∧ b ≤ 1039*1039 ∧ 0 < r ∧ r ≤ 1039+1 ∧
      m+405000000 = 1+1294*b+r ∧
      ∀ x y z, x ≤ 1294 → y ≤ b → z ≤ r → (1039 < y → z = r) → 1+x*y+z ≠ m := by
  exact from_interval_general (a := 1294) (q := 1039) (L := 1349644) (d := 4)
    (by decide) (by decide) (by decide) lo hi (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) max_divisor_example

end Erickson.AffineDivisor
#print axioms Erickson.AffineDivisor.example_interval
