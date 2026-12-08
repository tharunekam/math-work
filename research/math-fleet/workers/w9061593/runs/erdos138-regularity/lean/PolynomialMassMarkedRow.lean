import CubicInverseCore

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- Positively weighted vertices project to many physical inputs even if
individual right atoms have arbitrarily small weight. -/
theorem projection_ratio_without_atom_cutoff {c s K beta : ℝ}
    (bpos : 0<beta) (capped : c≤K) (projection : beta≤ s) (cn : 0≤c) :
    c/s≤K/beta := by
  have sp : 0<s := bpos.trans_le projection
  apply (div_le_div_iff₀ sp bpos).mpr
  exact (mul_le_mul_of_nonneg_left projection cn).trans
    (mul_le_mul_of_nonneg_right capped sp.le)

/-- The light fourth Fourier modes cannot erase the positive zero mode
of the original exact core after the true heavy characters are controlled. -/
theorem near_core_fourfold_positive (a zero strong tail value : ℝ)
    (apos : 0<a) (z : a^4/16≤zero) (s : 0≤ strong) (b : tail≤a^4/256)
    (decompose : zero+strong-tail≤value) : 0<value := by
  have pos : 0<a^4 := pow_pos apos 4
  linarith

end E138Regularity.Higher
