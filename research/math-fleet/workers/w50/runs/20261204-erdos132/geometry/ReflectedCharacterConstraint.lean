import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Erdos132.ReflectedCharacterConstraint

/-- If a chord between two distinct unit phases is parallel to a third radius,
the latter squared phase is the negative of the endpoint product. -/
theorem parallel_chord {K : Type*} [Field K] {a b c : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hne : a ≠ b)
    (h : (a-b)/c = (a⁻¹-b⁻¹)*c) : c^2 = -a*b := by
  field_simp [ha, hb, hc] at h
  have hp : (a-b)*(a*b+c^2) = 0 := by linear_combination h
  have hz := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne)
  linear_combination hz

/-- The first coordinate is annihilated by the character determinant times a
common annihilator of the two character values. This remains valid for negative
exponents and for all abelian phase groups. -/
theorem first_character_det {G : Type*} [CommGroup G] (p q : G)
    (a b c d n : ℤ) (h₁ : (p^a*q^b)^n = 1) (h₂ : (p^c*q^d)^n = 1) :
    p^((a*d-c*b)*n) = 1 := by
  have h₃ : p^(a*n*d)*q^(b*n*d) = 1 := by
    simpa only [mul_zpow, ← zpow_mul, one_zpow] using congrArg (fun z : G => z^d) h₁
  have h₄ : p^(c*n*b)*q^(d*n*b) = 1 := by
    simpa only [mul_zpow, ← zpow_mul, one_zpow] using congrArg (fun z : G => z^b) h₂
  have hn : d*n*b = b*n*d := by ring
  rw [hn] at h₄
  have hp : p^(a*n*d) = p^(c*n*b) := mul_right_cancel (h₃.trans h₄.symm)
  have he : (a*d-c*b)*n = a*n*d-c*n*b := by ring
  rw [he, zpow_sub, hp, div_self]

/-- Independent finite-order character conditions constrain both coordinates. -/
theorem both_character_dets {G : Type*} [CommGroup G] (p q : G)
    (a b c d n : ℤ) (h₁ : (p^a*q^b)^n = 1) (h₂ : (p^c*q^d)^n = 1) :
    p^((a*d-c*b)*n) = 1 ∧ q^((b*c-d*a)*n) = 1 := by
  refine ⟨first_character_det p q a b c d n h₁ h₂, ?_⟩
  apply first_character_det q p b a d c n
  · simpa only [mul_comm] using h₁
  · simpa only [mul_comm] using h₂

#print axioms parallel_chord
#print axioms first_character_det
#print axioms both_character_dets

end Erdos132.ReflectedCharacterConstraint
