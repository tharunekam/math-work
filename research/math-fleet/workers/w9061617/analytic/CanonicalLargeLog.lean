import CanonicalPhases
import LargeLogDyadic

namespace Fleet687.ClassicalPairs
open Finset

/-- The precise pointwise large-scale estimate from the verified W843 source,
using the same sharp Fourier formula as the small-scale and shifted phases. -/
theorem large_log_in_original_phase {c : ℝ} {P m : ℕ} (cp : 0<c) (P1 : 1 ≤ P)
    (pm : P ≤ m) (right : m<2*P) (scale : c ≤ P) (upper : (P:ℝ) ≤ 256*c^2) :
    ‖∑ n∈Icc P m, É.æ (É.Ý c n)‖ ≤ 64*Real.sqrt (P:ℝ) := by
  have same : (∑ n∈Icc P m, É.æ (É.Ý c n))=∑ n∈Icc P m, windowLog c n := by
    apply sum_congr rfl
    intro n hn
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast P1.trans (mem_Icc.mp hn).1
    unfold É.æ É.Ý windowLog cisPhase
    rw [max_eq_right (by linarith : (1/2:ℝ) ≤ n)]
    congr 1
    push_cast
    ring
  rw [same]
  exact large_log_poisson cp P1 pm right scale upper

#print axioms large_log_in_original_phase
end Fleet687.ClassicalPairs
