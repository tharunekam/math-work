import Mathlib

namespace W163.ConditionalSlices

/-- Conditional fiber inequalities add without losing the common density factor. -/
theorem sum_section_bound {ι : Type*} (s : Finset ι) (a b : ι → ℕ)
    (p q : ℕ) (h : ∀ i ∈ s, q * a i ≤ p * b i) :
    q * (∑ i ∈ s, a i) ≤ p * (∑ i ∈ s, b i) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum h

/-- Denominator-cleared iteration of uniform conditional bounds. -/
theorem conditional_chain (mass : ℕ → ℕ) (p q : ℕ)
    (h : ∀ i, q * mass (i+1) ≤ p * mass i) (n : ℕ) :
    q^n * mass n ≤ p^n * mass 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      q^(n+1)*mass (n+1) = q^n*(q*mass (n+1)) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ q^n*(p*mass n) := Nat.mul_le_mul_left _ (h n)
      _ = p*(q^n*mass n) := by ac_rfl
      _ ≤ p*(p^n*mass 0) := Nat.mul_le_mul_left _ ih
      _ = p^(n+1)*mass 0 := by rw [pow_succ]; ac_rfl

/-- A unique nonzero pivot in a purported binary linear relation is impossible. -/
theorem pivot_contradiction {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (i : ι) (hi : i ∈ s) (a : ι → ZMod 2)
    (h1 : a i = 1) (h0 : ∀ j ∈ s, j ≠ i → a j = 0) :
    (∑ j ∈ s, a j) ≠ 0 := by
  have hs : (∑ j ∈ s, a j) = a i :=
    Finset.sum_eq_single i (fun j hj hji => h0 j hj hji)
      (fun hn => False.elim (hn hi))
  rw [hs, h1]
  decide

/-- Subtracting the inherited radical from the perpendicular dimension
leaves no more than the codimension of the missing constraints. -/
theorem radical_quotient_budget (n r e q z : ℕ)
    (hn : n ≤ r+e) (hz : r ≤ z) (hq : q+z = n) : q ≤ e := by
  omega

#print axioms sum_section_bound
#print axioms conditional_chain
#print axioms pivot_contradiction
#print axioms radical_quotient_budget

end W163.ConditionalSlices
