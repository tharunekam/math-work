module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace W101.ContactEquations

variable {E I : Type*} [Fintype E] [Fintype I]

/-- An orientation determines at most one outer side when the boundary
coefficient differs from the determinant. -/
theorem side_unique (q s t : ℤ) (boundary sign : E → ℤ) (hq : q ≠ 0)
    (hs : q*s = ∑ j, boundary j * sign j)
    (ht : q*t = ∑ j, boundary j * sign j) : s = t :=
  mul_left_cancel₀ hq (hs.trans ht.symm)

/-- Eliminating the side from a tile-size equation gives an identity in the
integer orientation signs. The coefficient q may have either sign. -/
theorem eliminate (q d a s k : ℤ) (boundary coeff sign : E → ℤ)
    (exterior : (∑ j, boundary j * sign j) = q*s)
    (tile : a*s + (∑ j, coeff j * sign j) = d*(2*k+1)) :
    (∑ j, (q*coeff j + a*boundary j) * sign j) = 2*d*q*k + q*d := by
  calc
    _ = ∑ j, (q*(coeff j * sign j) + a*(boundary j * sign j)) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = q*(∑ j, coeff j * sign j) + a*(∑ j, boundary j * sign j) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = q*(a*s + ∑ j, coeff j * sign j) := by rw [exterior]; ring
    _ = 2*d*q*k + q*d := by rw [tile]; ring

/-- Every integral realization passes every weighted modular filter used by
the orientation search. -/
theorem weighted_filter (q d s : ℤ) (boundary sign : E → ℤ)
    (a k weight : I → ℤ) (coeff : I → E → ℤ)
    (exterior : (∑ j, boundary j * sign j) = q*s)
    (tile : ∀ i, a i*s + (∑ j, coeff i j * sign j) = d*(2*k i+1)) :
    2*d*q ∣ (∑ i, weight i * (∑ j, (q*coeff i j + a i*boundary j) * sign j)) -
        q*d*(∑ i, weight i) := by
  refine ⟨∑ i, weight i*k i, ?_⟩
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eliminate q d (a i) s (k i) boundary (coeff i) sign exterior (tile i)]
  ring

end W101.ContactEquations

#print axioms W101.ContactEquations.side_unique
#print axioms W101.ContactEquations.eliminate
#print axioms W101.ContactEquations.weighted_filter
