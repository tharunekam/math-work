import RationalLatticeRare

namespace Erdos132.GaussianLatticeRare
open Erdos132.DiameterArc
open OMA.S_erdos_132 (rareDistances)

/-- An explicit uniform threshold for the asymptotic assertion on rational sites. -/
theorem rare_at_threshold (k : ℕ) (A : Finset Plane) (coord : Plane → ℚ × ℚ)
    (coordinates : ∀ x ∈ A, ((coord x).1 : ℝ)=x 0 ∧ ((coord x).2 : ℝ)=x 1)
    (large : 2^k ≤ A.card) : k ≤ (rareDistances A).card :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    (large.trans (rational_coordinates A coord coordinates))

/-- Five rational sites already force three rare lengths since two would allow at most four sites. -/
theorem three_rare_from_five (A : Finset Plane) (coord : Plane → ℚ × ℚ)
    (coordinates : ∀ x ∈ A, ((coord x).1 : ℝ)=x 0 ∧ ((coord x).2 : ℝ)=x 1)
    (large : 5 ≤ A.card) : 3 ≤ (rareDistances A).card := by
  by_contra! h
  have le : (rareDistances A).card≤2 := by omega
  have hpow : (2:ℕ)^(rareDistances A).card ≤ 2^2 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mpr le
  have bound := (rational_coordinates A coord coordinates).trans hpow
  omega

end Erdos132.GaussianLatticeRare

#print axioms Erdos132.GaussianLatticeRare.rare_at_threshold
#print axioms Erdos132.GaussianLatticeRare.three_rare_from_five
