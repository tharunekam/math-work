import Mathlib

open scoped BigOperators

namespace W57.TerminalMotif

/-- Aggregate finite class bounds, without charging long arcs per motif. -/
theorem sum_class_bounds {ι : Type*} (s : Finset ι)
    (g c m : ι → ℝ) (a b : ℝ)
    (h : ∀ i ∈ s, g i ≤ a * c i + b * m i) :
    ∑ i ∈ s, g i ≤ a * (∑ i ∈ s, c i) + b * (∑ i ∈ s, m i) := by
  calc
    ∑ i ∈ s, g i ≤ ∑ i ∈ s, (a * c i + b * m i) :=
      Finset.sum_le_sum h
    _ = a * (∑ i ∈ s, c i) + b * (∑ i ∈ s, m i) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- The finite exceptional-terminal budget, conditional on the geometric
count and the original terminal lower bound. -/
theorem exceptional_budget (D T g b K M L eps : ℝ)
    (hT : D ≤ T) (hpart : T = g + b)
    (hg : g ≤ K*(2+2*Real.pi*D/L)+75*M*L^2+800*M*eps*D*L) :
    D - (K*(2+2*Real.pi*D/L)+75*M*L^2+800*M*eps*D*L) ≤ b := by
  linarith only [hT,hpart,hg]

/-- Count a finite collection of high-error sites from a sum budget. -/
theorem high_error_count {ι : Type*} (s : Finset ι) (e : ι → ℝ)
    (eps S : ℝ) (heps : 0 < eps)
    (h : ∀ i ∈ s, eps ≤ e i) (hS : (∑ i ∈ s, e i) ≤ S) :
    (s.card : ℝ) ≤ S / eps := by
  have hsum : (∑ _i ∈ s, eps) ≤ ∑ i ∈ s, e i := Finset.sum_le_sum h
  have hmul : (s.card : ℝ) * eps ≤ S := by
    simpa [mul_comm] using le_trans hsum hS
  exact (le_div_iff₀ heps).mpr hmul

/-- Conditional contradiction for a bound below the terminal count. -/
theorem strict_budget_contradiction (D g b C : ℝ)
    (hD : 0 < D) (ht : D ≤ g+b)
    (hg : g ≤ C*D) (hb : b ≤ (1/4)*D) (hC : C ≤ 1/2) : False := by
  have h := mul_le_mul_of_nonneg_right hC hD.le
  linarith only [hD,ht,hg,hb,h]

#print axioms sum_class_bounds
#print axioms exceptional_budget
#print axioms high_error_count
#print axioms strict_budget_contradiction

end W57.TerminalMotif
