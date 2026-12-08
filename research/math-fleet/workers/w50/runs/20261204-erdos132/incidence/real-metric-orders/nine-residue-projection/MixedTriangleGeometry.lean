import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos132.F9MixedTriangle

def sq (x y : ℝ) := x ^ 2 + y ^ 2

theorem cyclic_equal (x y p q z : ℝ) (hz : z ^ 2 = 3)
    (plus : sq (x + p) (y + q) =
      sq (x + (-p - z*q)/2) (y + (z*p - q)/2))
    (minus : sq (x + p) (y + q) =
      sq (x + (-p + z*q)/2) (y + (-z*p - q)/2)) :
    sq x y * sq p q = 0 := by
  unfold sq at plus minus ⊢
  have hd : 6 * (x*p + y*q) = 0 := by
    linear_combination plus + minus + ((p^2 + q^2)/2)*hz
  have hc : (2*z) * (x*q - y*p) = 0 := by
    linear_combination plus - minus
  have hn : z ≠ 0 := by
    intro h
    rw [h] at hz
    norm_num at hz
  have dot := (mul_eq_zero.mp hd).resolve_left (by norm_num)
  have det := (mul_eq_zero.mp hc).resolve_left (mul_ne_zero (by norm_num) hn)
  calc
    (x^2 + y^2) * (p^2 + q^2) =
        (x*p + y*q)^2 + (x*q - y*p)^2 := by ring
    _ = 0 := by rw [dot, det]; norm_num

theorem three_on_line {A B C s t u : ℝ} (ha : A ≠ 0)
    (hst : A*s^2+B*s+C = A*t^2+B*t+C)
    (hsu : A*s^2+B*s+C = A*u^2+B*u+C) :
    s = t ∨ s = u ∨ t = u := by
  by_cases hst' : s = t
  · exact Or.inl hst'
  by_cases hsu' : s = u
  · exact Or.inr (Or.inl hsu')
  have d₁ : (s-t)*(A*(s+t)+B)=0 := by linear_combination hst
  have d₂ : (s-u)*(A*(s+u)+B)=0 := by linear_combination hsu
  have e₁ := (mul_eq_zero.mp d₁).resolve_left (sub_ne_zero.mpr hst')
  have e₂ := (mul_eq_zero.mp d₂).resolve_left (sub_ne_zero.mpr hsu')
  have last : A*(t-u)=0 := by linear_combination e₁ - e₂
  exact Or.inr (Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp last).resolve_left ha)))

theorem repeated_offset {K : Type*} [Field K] {u v p q : K}
    (hp : p ≠ 0) (hq : q ≠ 0) (hne : p ≠ q)
    (equal : v/p - u*p = v/q - u*q) : v = -(u*p*q) := by
  have relation : v*q - u*p*(p*q) = v*p - u*q*(p*q) := by
    calc
      v*q - u*p*(p*q) = (v/p - u*p)*(p*q) := by field_simp [hp] <;> ring
      _ = (v/q - u*q)*(p*q) := by rw [equal]
      _ = v*p - u*q*(p*q) := by field_simp [hq] <;> ring
  have factor : (p-q)*(v+u*p*q) = 0 := by linear_combination -relation
  have value := (mul_eq_zero.mp factor).resolve_left (sub_ne_zero.mpr hne)
  linear_combination value

theorem concentric_ratio {K : Type*} [Field K] {t w : K}
    (ht : t ≠ 0) (hw : w ≠ 0) :
    (t⁻¹-1)*(w-1)*t = (t-1)*(w⁻¹-1)*w := by
  field_simp [ht, hw] <;> ring

end Erdos132.F9MixedTriangle

#print axioms Erdos132.F9MixedTriangle.cyclic_equal
#print axioms Erdos132.F9MixedTriangle.three_on_line
#print axioms Erdos132.F9MixedTriangle.repeated_offset
#print axioms Erdos132.F9MixedTriangle.concentric_ratio
