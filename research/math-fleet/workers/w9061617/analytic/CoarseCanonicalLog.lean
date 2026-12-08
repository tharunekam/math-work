import CanonicalPhases
import CoarseLargeLog

namespace Fleet687.ClassicalPairs
open Finset

theorem canonical_log_sum_eq (c : ℝ) {P m : ℕ} (P1 : 1 ≤ P) :
    (∑ n∈Icc P m, É.æ (É.Ý c n)) = ∑ n∈Icc P m, windowLog c n := by
  apply sum_congr rfl
  intro n hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast P1.trans (mem_Icc.mp hn).1
  unfold É.æ É.Ý windowLog cisPhase
  rw [max_eq_right (by linarith : (1/2:ℝ) ≤ n)]
  congr 1
  push_cast
  ring

/-- Uniform high-scale bound in the canonical phase convention. -/
theorem coarse_large_log_in_original_phase {c : ℝ} {P m : ℕ} (cp : 0<c) (P1 : 1 ≤ P)
    (pm : P ≤ m) (right : m<2*P) (scale : c ≤ P) (upper : (P:ℝ) ≤ 256*c^2) :
    ‖∑ n∈Icc P m, É.æ (É.Ý c n)‖ ≤ 800*Real.sqrt (P:ℝ) := by
  rw [canonical_log_sum_eq c P1]
  exact coarse_large_log cp P1 pm right scale upper

#print axioms coarse_large_log_in_original_phase
end Fleet687.ClassicalPairs
