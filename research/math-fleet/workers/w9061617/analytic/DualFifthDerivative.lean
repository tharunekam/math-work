import DualFrequencyJet
import HigherDerivativeTest

namespace Fleet687.ClassicalPairs
open Finset

/-- Uniform fifth-derivative control for the transformed shifted logarithm,
on any integer subinterval of its stationary-frequency band. -/
theorem dual_fifth_derivative :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {h U L : ℝ} {P a b : ℕ},
      0 < h → h ≤ 1 → 0 < U → 0 < L → 0 < P → P ≤ a → b ≤ 2*P →
      (∀ x ∈ Set.Icc (a:ℝ) b, 1/6 ≤ L*x ∧ L*x ≤ 1) →
      ∀ {W D : ℝ}, 0 < W → W ≤ 1 → W ≤ D → 1/(P:ℝ) ≤ W^8 →
      (U*L^4*C)/(P*Real.sqrt (U*L^5*c)) ≤ D^8*W^7 →
      (1/(P*Real.sqrt (U*L^5*c)))*W^7 ≤ D^8 →
      ‖∑ n ∈ Icc a b, cisPhase (U*shiftedLegendre h (L*n))‖ / P ≤ 1025*D := by
  obtain ⟨c,C,cp,Cp,jets⟩ := legendreJet_fifth_constants
  refine ⟨c,C,cp,Cp,?_⟩
  intro h U L P a b hh h1 up lp pp left right band W D wp ws wd endpoint lead inv
  have inside {x : ℝ} (hx : x ∈ Set.Icc (a:ℝ) b) : 1/12 < L*x := by linarith [(band x hx).1]
  have slope (x : ℝ) (hx : x ∈ Set.Icc (a:ℝ) b) : |dualJet h U L 4 x| ≤ U*L^4*C := by
    have bound := jets h (L*x) hh h1 (band x hx).1 (band x hx).2
    rw [dualJet,max_eq_right (inside hx).le,abs_mul,abs_of_nonneg (by positivity : 0 ≤ U*L^4)]
    exact mul_le_mul_of_nonneg_left bound.1 (by positivity)
  have curvature (x : ℝ) (hx : x ∈ Set.Icc (a:ℝ) b) : dualJet h U L 5 x ≤ -(U*L^5*c) := by
    have bound := jets h (L*x) hh h1 (band x hx).1 (band x hx).2
    rw [dualJet,max_eq_right (inside hx).le,←mul_neg]
    exact mul_le_mul_of_nonneg_left bound.2 (by positivity)
  have result := higher_derivative_test (dualJet h U L) (r:=3) pp left right
    (dualJet_continuous hh U L) (μ:=U*L^4*C) (λ₀:=U*L^5*c) (by positivity) (by positivity)
    (fun k x hx ↦ dualJet_derivative hh (inside hx) k) slope (Or.inr curvature)
    wp ws wd (by norm_num; exact endpoint) (by norm_num; exact lead) (by norm_num; exact inv)
  have eq : (∑ n ∈ Icc a b, cisPhase (dualJet h U L 0 n)) =
      ∑ n ∈ Icc a b, cisPhase (U*shiftedLegendre h (L*n)) := by
    apply sum_congr rfl
    intro n hn
    have member : (n:ℝ) ∈ Set.Icc (a:ℝ) b := by
      obtain ⟨lower,upper⟩ := mem_Icc.mp hn
      exact ⟨by exact_mod_cast lower,by exact_mod_cast upper⟩
    simp only [dualJet,max_eq_right (inside member).le,pow_zero,mul_one,legendreJet]
  rw [eq] at result
  norm_num at result
  exact result

#print axioms dual_fifth_derivative
end Fleet687.ClassicalPairs
