import FiniteFresnel
import LogWindowPhase

namespace Fleet687.ClassicalPairs
open Finset

private theorem cisPhase_neg (x : ℝ) : cisPhase (-x) = (starRingEnd ℂ) (cisPhase x) := by
  unfold cisPhase
  rw [←Complex.exp_conj]
  congr 1
  simp

/-- The B-dual for an unshifted logarithm is its conjugate, up to one constant
unit independent of the integer frequency. -/
theorem conjugate_log_stationary (U : ℝ) {L n : ℝ} (lp : 0 < L) (np : 0 < n) :
    cisPhase (U*(Real.log ((L*n)⁻¹)-(L*n)*(L*n)⁻¹)) =
      cisPhase (-U*(Real.log L+1)) * (starRingEnd ℂ) (cisPhase (U*Real.log n)) := by
  have nz := (mul_pos lp np).ne'
  rw [Real.log_inv,Real.log_mul lp.ne' np.ne',mul_inv_cancel₀ nz]
  rw [←cisPhase_neg,←cisPhase_add]
  congr 1
  ring

theorem conjugate_log_prefix_norm (T : ℝ) {L : ℝ} (lp : 0 < L) {a b : ℕ} (one : 1 ≤ a) :
    ‖∑ n ∈ Icc a b, cisPhase ((2*Real.pi*T)*(Real.log ((L*n)⁻¹)-(L*n)*(L*n)⁻¹))‖ =
      ‖∑ n ∈ Icc a b, windowLog T n‖ := by
  let A := cisPhase (-(2*Real.pi*T)*(Real.log L+1))
  have term {n : ℕ} (hn : n ∈ Icc a b) :
      cisPhase ((2*Real.pi*T)*(Real.log ((L*n)⁻¹)-(L*n)*(L*n)⁻¹)) =
        A*(starRingEnd ℂ) (windowLog T n) := by
    have np : (1:ℝ) ≤ n := by exact_mod_cast one.trans (mem_Icc.mp hn).1
    rw [conjugate_log_stationary _ lp (by linarith : 0 < (n:ℝ)),windowLog,
      max_eq_right (by linarith : (1/2:ℝ) ≤ n)]
    dsimp only [A]
    rw [mul_assoc (2*Real.pi) T (Real.log n)]
  rw [Finset.sum_congr rfl (fun _ hn ↦ term hn),←Finset.mul_sum,←map_sum,norm_mul,Complex.norm_conj]
  simp [A,cisPhase_norm]

#print axioms conjugate_log_prefix_norm
end Fleet687.ClassicalPairs
