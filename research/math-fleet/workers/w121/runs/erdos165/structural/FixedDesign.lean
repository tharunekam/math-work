import Structural

namespace Ramsey165.Structural

/-- Joint moment of two Bernoulli(p) template star variables. The two leaves
either coincide, giving p, or they are distinct and independent, giving p². -/
def starMoment {K : Type*} [DecidableEq K] (p : ℚ) (a b : K) : ℚ :=
  if a = b then p else p^2

/-- Covariance of the two template-color indicators for fixed eligible
witnesses x,y. This is the exact covariance in the independent template model. -/
def starCov {V K L : Type*} [DecidableEq K] [DecidableEq L]
    (j : V → K) (l : V → L) (p q : ℚ) (x y : V) : ℚ :=
  starMoment p (j y) (j x) * starMoment q (l y) (l x) - (p*q)^2

private theorem localized_cov {V K L : Type*} [DecidableEq K] [DecidableEq L]
    (j : V → K) (l : V → L) {p q : ℚ} (hp : 0 ≤ p) (hq : 0 ≤ q) (x y : V) :
    starCov j l p q x y ≤
      (if j y=j x ∧ l y=l x then p*q else 0) +
      (if j y=j x then p*q^2 else 0) + (if l y=l x then p^2*q else 0) := by
  have h1 : 0 ≤ p*q^2 := by positivity
  have h2 : 0 ≤ p^2*q := by positivity
  have h3 : 0 ≤ (p*q)^2 := sq_nonneg _
  by_cases hj : j y = j x <;> by_cases hl : l y = l x <;>
    simp [starCov, starMoment, hj, hl] <;> nlinarith

/-- Finite covariance-sum bound for deterministic projection maps. Marginal
and joint fibre caps are the only assumptions on the coordinate design. -/
theorem fixed_projection_variance {V K L : Type*} [DecidableEq K] [DecidableEq L]
    (X : Finset V) (j : V → K) (l : V → L) {p q : ℚ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (s₁ s₂ t : ℕ)
    (size₁ : ∀ x ∈ X, (X.filter (fun y => j y=j x)).card ≤ s₁)
    (size₂ : ∀ x ∈ X, (X.filter (fun y => l y=l x)).card ≤ s₂)
    (both : ∀ x ∈ X, (X.filter (fun y => j y=j x ∧ l y=l x)).card ≤ t) :
    (∑ x ∈ X, ∑ y ∈ X, starCov j l p q x y) ≤
      (X.card : ℚ) * (t*(p*q)+s₁*(p*q^2)+s₂*(p^2*q)) := by
  have indic (pred : V → Prop) [DecidablePred pred] (w : ℚ) :
      (∑ y ∈ X, if pred y then w else 0) = ((X.filter pred).card : ℚ)*w := by
    rw [← Finset.sum_filter]
    simp
  have localBound (x : V) (hx : x ∈ X) :
      (∑ y ∈ X, starCov j l p q x y) ≤ t*(p*q)+s₁*(p*q^2)+s₂*(p^2*q) := by
    calc
      _ ≤ ∑ y ∈ X, ((if j y=j x ∧ l y=l x then p*q else 0) +
          (if j y=j x then p*q^2 else 0) + (if l y=l x then p^2*q else 0)) :=
        Finset.sum_le_sum (fun y _ => localized_cov j l hp hq x y)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        indic, indic, indic]
      _ ≤ _ := add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (by exact_mod_cast both x hx) (by positivity))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast size₁ x hx) (by positivity)))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast size₂ x hx) (by positivity))
  calc
    _ ≤ ∑ _x ∈ X, ((t:ℚ)*(p*q)+s₁*(p*q^2)+s₂*(p^2*q)) := Finset.sum_le_sum localBound
    _ = _ := by simp

end Ramsey165.Structural

#print axioms Ramsey165.Structural.fixed_projection_variance
