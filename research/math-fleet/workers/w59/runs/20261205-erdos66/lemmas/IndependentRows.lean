import Mathlib.Tactic

namespace Erdos66Independent

/-- Each pair of alternating sum edges translates the current integer by t-s. -/
theorem alternating_rows_displacement {k : ℕ} {s t : ℤ} (v : ℕ → ℤ)
    (h₁ : ∀ j < k, v (2*j) + v (2*j+1) = s)
    (h₂ : ∀ j < k, v (2*j+1) + v (2*(j+1)) = t) :
    v (2*k) = v 0 + (k : ℤ)*(t-s) := by
  have displacement : ∀ j : ℕ, j ≤ k → v (2*j) = v 0 + (j : ℤ)*(t-s) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hj' : j < k := by omega
      have prev := ih (Nat.le_of_lt hj')
      rw [Nat.cast_succ]
      linear_combination prev + h₂ j hj' - h₁ j hj'
  exact displacement k le_rfl

/-- Distinct sum rows cannot support a nonempty closed alternating cycle. -/
theorem alternating_rows_no_return {k : ℕ} {s t : ℤ} (hk : 0 < k) (hst : s ≠ t)
    (v : ℕ → ℤ) (h₁ : ∀ j < k, v (2*j) + v (2*j+1) = s)
    (h₂ : ∀ j < k, v (2*j+1) + v (2*(j+1)) = t) :
    v (2*k) ≠ v 0 := by
  intro h
  have hD := alternating_rows_displacement v h₁ h₂
  have hprod : (k : ℤ)*(t-s) = 0 := by omega
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  exact hst (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hk')).symm

/-- The two path states have total weight Z and occupied terminal weight Z*Q.
Appending a Bernoulli vertex with weight p and edge factor 1+u yields these
two new unnormalized moments. Both identities hold for complex arguments. -/
theorem path_weight_update {K : Type*} [CommRing K] (a b Z Q p u : K)
    (hZ : a+b = Z) (hQ : b = Z*Q) :
    (1-p)*(a+b) + p*(a+(1+u)*b) = Z*(1+u*p*Q) ∧
    p*(a+(1+u)*b) = Z*p*(1+u*Q) := by
  constructor
  · calc
      _ = (a+b) + u*p*b := by ring
      _ = _ := by rw [hZ, hQ]; ring
  · calc
      _ = p*((a+b) + u*b) := by ring
      _ = _ := by rw [hZ, hQ]; ring

end Erdos66Independent

#print axioms Erdos66Independent.alternating_rows_no_return
#print axioms Erdos66Independent.path_weight_update
