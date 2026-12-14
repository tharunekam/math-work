import Mathlib

/-! Auxiliary arithmetic and subgroup facts for square-subfield saturation.
These are not a formalization of the entire graph construction. -/
namespace Erdos552.SquareSubfieldSaturation

theorem line_character_sum (s u t : ℤ) (ht : t = -1) :
    (s - 1) + (u - 1) * t = s - u := by
  rw [ht]
  ring

theorem label_capacity (s u Q h B : ℤ)
    (hQ : Q = s^2) (hh : h = s*u)
    (hB : 2*B = h-1-(s-u)) :
    Q-1-2*B = (s+1)*(s-u) := by
  rw [hB, hh, hQ]
  ring

theorem saturation (s u Q r k : ℤ)
    (hQ : Q = s^2) (hr : r = s*u)
    (hk : k = (s+1)*(s-u)) :
    r*(s+1) = s*(s+1)+(Q-1-k)*s := by
  rw [hQ, hr, hk]
  ring

theorem no_monochromatic_coset (s h Q V : ℝ)
    (hs : 0 < s) (hh : s ≤ h) (hQ : Q = s^2)
    (hV : V = Q-h) : ¬ h^2 ≤ V := by
  have hp : 0 < h := lt_of_lt_of_le hs hh
  have hsq : s^2 ≤ h^2 := by nlinarith [sq_nonneg (h-s)]
  rw [hV, hQ]
  linarith

theorem symmetric_coset_center {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] (P : Submodule F V)
    (b : V) (h2 : (2 : F) ≠ 0) (hb : (2 : F) • b ∈ P) :
    b ∈ P := by
  have hm := P.smul_mem (2 : F)⁻¹ hb
  rw [smul_smul, inv_mul_cancel₀ h2, one_smul] at hm
  exact hm

end Erdos552.SquareSubfieldSaturation

#print axioms Erdos552.SquareSubfieldSaturation.line_character_sum
#print axioms Erdos552.SquareSubfieldSaturation.label_capacity
#print axioms Erdos552.SquareSubfieldSaturation.saturation
#print axioms Erdos552.SquareSubfieldSaturation.no_monochromatic_coset
#print axioms Erdos552.SquareSubfieldSaturation.symmetric_coset_center
