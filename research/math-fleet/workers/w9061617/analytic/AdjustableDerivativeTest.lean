import CorrelationCurvature
import ShiftBoxWeights

namespace Fleet687.ClassicalPairs
open Finset

private theorem valid_shift_data (H : ℕ → ℕ) {j : ℕ} {hs : List ℕ}
    (valid : validShifts H j hs) : hs.length = j ∧ ∀ h ∈ hs, 0 < h := by
  induction j generalizing hs with
  | zero =>
    change hs = [] at valid
    subst hs
    simp
  | succ j ih =>
    cases hs with
    | nil => exact False.elim valid
    | cons h hs =>
      obtain ⟨last,rest⟩ := valid
      obtain ⟨len,pos⟩ := ih rest
      refine ⟨by simp [len],?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | includes
      · exact (mem_Ico.mp last).1
      · exact pos k includes

/-- A higher-derivative bound with adjustable shifts at every level. The only
remaining conditions are numerical inequalities for the chosen shift sizes. -/
theorem adjustable_derivative_test (F : ℕ → ℝ → ℝ) {P a b r : ℕ} (H : ℕ → ℕ)
    (p : 0 < P) (left : P ≤ a) (right : b ≤ 2*P)
    (hH : ∀ i, 0 < H i) (hHP : ∀ i, i < r → H i ≤ P)
    (cont : Continuous (F 0)) {μ λ₀ : ℝ} (μpos : 0 ≤ μ) (λpos : 0 < λ₀)
    (chain : ∀ k x, x ∈ Set.Icc (a:ℝ) b → HasDerivAt (F k) (F (k+1) x) x)
    (slope : ∀ x ∈ Set.Icc (a:ℝ) b, |F (1+r) x| ≤ μ)
    (curvature : (∀ x ∈ Set.Icc (a:ℝ) b, λ₀ ≤ F (2+r) x) ∨
      (∀ x ∈ Set.Icc (a:ℝ) b, F (2+r) x ≤ -λ₀))
    {W B : ℝ} (w : 0 ≤ W)
    (diagonal : ∀ j, j < r → 1/(H j : ℝ) ≤ W^(2^(j+1)))
    (budget : 17/P + (((36*μ/Real.sqrt λ₀)/P)*(∏ i ∈ range r, Real.sqrt (H i)) +
        ((90/Real.sqrt λ₀)/P)*(∏ i ∈ range r, 2/Real.sqrt (H i))) ≤ B*W^(2^r)) :
    ‖∑ n ∈ Icc a b, cisPhase (F 0 n)‖ / P ≤ max 1 (max 8 B)*W := by
  let f := fun n : ℕ ↦ F 0 n / (2*Real.pi)
  have weighted := average_terminal_halves H r (correlationRatio f P a b) hH
    (by positivity : 0 ≤ (17:ℝ)/P)
    (by positivity : 0 ≤ (36*μ/Real.sqrt λ₀)/(P:ℝ))
    (by positivity : 0 ≤ (90/Real.sqrt λ₀)/(P:ℝ)) (by
      intro hs valid
      obtain ⟨order,pos⟩ := valid_shift_data H valid
      exact correlationRatio_curvature F hs p left pos cont μpos λpos chain
        (by simpa only [order] using slope) (by simpa only [order] using curvature))
  have result := iterate_finite_A f H left right hH hHP w diagonal (weighted.trans budget)
  simpa only [f,canonical_radian] using result

#print axioms adjustable_derivative_test
end Fleet687.ClassicalPairs
