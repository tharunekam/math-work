import Mathlib

/-! Arithmetic interfaces for the convex pocket and refill estimates.
The geometric pocket decomposition, area estimates and lattice averaging
are hypotheses rather than formally asserted here. -/
namespace W57.ConvexPockets

theorem occupied_pocket_charge {L c M : ℝ}
    (hc : 0 ≤ c) (hcl : c ≤ L) (hLM : L ≤ M)
    (hheight : 3 ≤ L^2-c^2) :
    3 ≤ 2*M*(L-c) := by
  have hp : 0 ≤ (L-c)*(2*M-(L+c)) := mul_nonneg
    (sub_nonneg.mpr hcl) (by linarith only [hcl,hLM])
  nlinarith only [hp,hheight]

theorem pocket_squared_capacity {L c m : ℝ}
    (hc : 0 ≤ c) (hcl : c ≤ L)
    (hpack : m^2 ≤ L^2*(L^2-c^2)) :
    m^2 ≤ 2*L^3*(L-c) := by
  have hp : 0 ≤ L^2*(L-c)^2 := mul_nonneg (sq_nonneg L) (sq_nonneg (L-c))
  nlinarith only [hp,hpack]

theorem refill_count {n gain cover : ℕ} (h : cover ≤ gain) :
    n ≤ n+gain-cover := by omega

theorem aggregate_refill {m a e C P tau rho gain : ℝ}
    (hrho : 0 ≤ rho) (hC : C ≤ P)
    (hgain : rho*(a-2*e-2*C+P)-m ≤ gain)
    (hcap : gain ≤ tau-1) :
    rho*(a-2*e-P)-tau+1 ≤ m := by
  have hp := mul_le_mul_of_nonneg_left
    (show a-2*e-P ≤ a-2*e-2*C+P by linarith only [hC]) hrho
  linarith only [hp,hgain,hcap]

end W57.ConvexPockets
