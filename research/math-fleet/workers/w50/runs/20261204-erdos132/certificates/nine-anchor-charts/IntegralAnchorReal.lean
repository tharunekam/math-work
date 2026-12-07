import IntegralAnchor
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Erdos132.IntegralAnchor

noncomputable def value (β : ℝ) (x : Coeff) : ℝ := x.1+x.2*β

theorem value_plus (β : ℝ) (u v : Coeff) : value β (plus u v) = value β u + value β v := by
  simp only [value,plus,Int.cast_add]
  ring

theorem value_minus (β : ℝ) (u v : Coeff) : value β (minus u v) = value β u - value β v := by
  simp only [value,minus,Int.cast_sub]
  ring

theorem value_scale (β : ℝ) (c : ℤ) (u : Coeff) : value β (scale c u) = (c:ℝ)*value β u := by
  simp only [value,scale,Int.cast_mul]
  ring

theorem value_multiply (d : Datum) {β : ℝ}
    (shape : β^2 = (d.trace:ℝ)*β+d.constant) (u v : Coeff) :
    value β (multiply d u v) = value β u * value β v := by
  simp only [value,multiply,Int.cast_add,Int.cast_mul]
  linear_combination -(u.2:ℝ)*(v.2:ℝ)*shape

theorem value_injective {β : ℝ} (irr : Irrational β) : Function.Injective (value β) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ same
  change (a:ℝ)+(b:ℝ)*β=(c:ℝ)+(d:ℝ)*β at same
  by_cases bd : b=d
  · subst d
    have ac : (a:ℝ)=c := add_right_cancel same
    exact Prod.ext (by exact_mod_cast ac) rfl
  · have nonzero : (b:ℝ)-(d:ℝ)≠0 := sub_ne_zero.mpr (by exact_mod_cast bd)
    exfalso
    apply irr
    refine ⟨((c:ℚ)-a)/((b:ℚ)-d),?_⟩
    push_cast
    apply (div_eq_iff nonzero).mpr
    linear_combination -same

theorem root_irrational {β : ℝ} {T C : ℤ} (shape : β^2=(T:ℝ)*β+C)
    (nonsquare : ¬IsSquare (T^2+4*C)) : Irrational β := by
  rintro ⟨q,rfl⟩
  have rel : q^2=(T:ℚ)*q+C := by exact_mod_cast shape
  apply nonsquare
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨2*q-(T:ℚ),?_⟩
  push_cast
  linear_combination -4*rel

/-- Recover the single real quadratic parameter from one nonconstant old label.
All hypotheses on distance values are homogeneous polynomial equations. -/
theorem projective_parameter {ι : Type*} (x u v : ι → ℝ) (D T C x₀ : ℝ) (j : ι)
    (vj : v j ≠ 0) (base : x₀ ≠ 0)
    (lines : ∀ i, v j*(D*x i-u i*x₀)=v i*(D*x j-u j*x₀))
    (quadratic : (D*x j-u j*x₀)^2-T*(v j*x₀)*(D*x j-u j*x₀)-C*(v j*x₀)^2=0) :
    ∃ β : ℝ, β^2=T*β+C ∧ ∀ i,D*x i = x₀*(u i+v i*β) := by
  let β := (D*x j-u j*x₀)/(v j*x₀)
  have den : v j*x₀≠0 := mul_ne_zero vj base
  have clear : β*(v j*x₀)=D*x j-u j*x₀ := div_mul_cancel₀ _ den
  refine ⟨β,?_,?_⟩
  · have prodZero : (v j*x₀)^2*(β^2-T*β-C)=0 := calc
      _ = (β*(v j*x₀))^2 - T*(v j*x₀)*(β*(v j*x₀))-C*(v j*x₀)^2 := by ring
      _ = 0 := by rw [clear]; exact quadratic
    have hz := (mul_eq_zero.mp prodZero).resolve_left (pow_ne_zero _ den)
    linear_combination hz
  · intro i
    apply sub_eq_zero.mp
    have prodZero : v j*(D*x i-x₀*(u i+v i*β))=0 := by
      linear_combination lines i - v i*clear
    exact (mul_eq_zero.mp prodZero).resolve_left vj

end Erdos132.IntegralAnchor
#print axioms Erdos132.IntegralAnchor.value_multiply
#print axioms Erdos132.IntegralAnchor.value_injective
#print axioms Erdos132.IntegralAnchor.root_irrational
#print axioms Erdos132.IntegralAnchor.projective_parameter
