import Mathlib

/-! Uniqueness of triples in a fiber of the map given by a field endomorphism. -/

namespace W65.GoldTriples

variable {K : Type*} [Field K]

/-- The polynomial function associated with the endomorphism. -/
def gold (σ : K →+* K) (x : K) : K := x * σ x + x

/-- The two differences in the fiber equations determine separate equations for the
normalized starting point and the image of the step. -/
private theorem normalized_equations (σ : K →+* K) {y d t : K} (hd : d ≠ 0)
    (first : gold σ (d * y) = gold σ (d * y + d))
    (second : gold σ (d * y) = gold σ (d * y + t * d)) :
    σ d * (σ y + y + 1) = -1 ∧ (σ t - t) * y = t * (1 - σ t) := by
  simp only [gold, map_add, map_mul] at first second
  have first_prod : d * (σ d * (σ y + y + 1) + 1) = 0 := by
    linear_combination -first
  have second_prod : d * (σ d * (t * σ y + σ t * y + t * σ t) + t) = 0 := by
    linear_combination -second
  have h₁ := (mul_eq_zero.mp first_prod).resolve_left hd
  have h₂ := (mul_eq_zero.mp second_prod).resolve_left hd
  have hn : σ d ≠ 0 := by
    intro h
    simp [h] at h₁
  have cross : σ d * ((σ t - t) * y - t * (1 - σ t)) = 0 := by
    linear_combination h₂ - t * h₁
  exact ⟨by linear_combination h₁, sub_eq_zero.mp ((mul_eq_zero.mp cross).resolve_left hn)⟩

/-- For a fixed parameter outside the fixed field, a fiber triple with nonzero step
determines both its normalized starting point and its step. The argument applies in
particular to characteristic two. The two triples may lie in different fibers. -/
theorem quotient_and_step_unique (σ : K →+* K) (inj : Function.Injective σ)
    {t x d x' d' : K} (ht : σ t ≠ t) (hd : d ≠ 0) (hd' : d' ≠ 0)
    (first : gold σ x = gold σ (x + d))
    (second : gold σ x = gold σ (x + t * d))
    (first' : gold σ x' = gold σ (x' + d'))
    (second' : gold σ x' = gold σ (x' + t * d')) :
    x / d = x' / d' ∧ d = d' := by
  have recover (a b : K) (hb : b ≠ 0) : b * (a / b) = a := by field_simp
  obtain ⟨step, ratio⟩ := normalized_equations σ (y := x / d) (t := t) hd
    (by simpa only [recover x d hd] using first) (by simpa only [recover x d hd] using second)
  obtain ⟨step', ratio'⟩ := normalized_equations σ (y := x' / d') (t := t) hd'
    (by simpa only [recover x' d' hd'] using first') (by simpa only [recover x' d' hd'] using second')
  have same_ratio : x / d = x' / d' := by
    have h : (σ t - t) * (x / d - x' / d') = 0 := by linear_combination ratio - ratio'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ht))
  rw [same_ratio] at step
  have hn : σ (x' / d') + x' / d' + 1 ≠ 0 := by
    intro h
    rw [h, mul_zero] at step'
    exact (neg_ne_zero.mpr one_ne_zero) step'.symm
  have h : (σ d - σ d') * (σ (x' / d') + x' / d' + 1) = 0 := by
    linear_combination step - step'
  exact ⟨same_ratio, inj (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hn))⟩

#print axioms quotient_and_step_unique

end W65.GoldTriples
