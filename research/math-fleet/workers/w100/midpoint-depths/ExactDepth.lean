import DepthPath
namespace SpectralAudit.Depth
open IntervalPolynomial

theorem first_valid_depth {p : List Rat} {n : Nat} (valid : check n p = true)
    (smaller : ∀ k < n, check k p = false) (k : Nat) :
    check k p = true ↔ n ≤ k := by
  constructor
  · intro hk
    apply Nat.le_of_not_gt
    intro h
    have impossible := smaller k h
    rw [hk] at impossible
    contradiction
  · intro h
    exact extend h p valid

#print axioms first_valid_depth
end SpectralAudit.Depth
