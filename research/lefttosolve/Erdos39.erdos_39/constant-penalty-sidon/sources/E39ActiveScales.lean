import CriticalSidonHeight

namespace DenseSidon.MixedRadix.E39ActiveScales
open Critical (rate rate_bounds)

/-- For the volume test used by the prime-word construction, either the upper
coefficient vanishes or the crude witness count must fit the larger label budget.
This is a bound on that sufficient test for choosing heights. -/
theorem pair_budget_barrier {d r u : ℝ} (d0 : 0 ≤ d) (dr : d ≤ r) (r1 : r ≤ 1)
    (u0 : 0 ≤ u) (dense : d ≤ (1-r)*u)
    (pair : u ≤ 1-r ∨ 2*r*(1+u) ≤ 1+r) : d ≤ rate := by
  by_contra! contrary
  have positive := rate_bounds.1
  rcases pair with small | counted
  · have upper := mul_le_mul (show 1-r ≤ (3:ℝ)/5 by linarith only [positive,contrary,dr])
      (show u ≤ (3:ℝ)/5 by linarith only [positive,contrary,dr,small]) u0 (by norm_num)
    nlinarith only [upper,dense,contrary,positive]
  · have a := mul_le_mul_of_nonneg_left dense (show 0 ≤ 2*r by linarith only [d0,dr])
    have b := mul_le_mul_of_nonneg_left
      (show 2*r*u ≤ 1-r by nlinarith only [counted]) (sub_nonneg.mpr r1)
    have comp := mul_le_mul_of_nonneg_right dr d0
    have mono : 1-r ≤ 1-d := by linarith only [dr]
    have square := mul_le_mul mono mono (sub_nonneg.mpr r1) (by linarith only [dr,r1])
    have room : d^2+2*d ≤ 1 := by nlinarith only [a,b,comp,square]
    have eq : rate^2+2*rate=1 := by
      unfold rate
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have impossible := mul_pos (sub_pos.mpr contrary)
      (show 0 < d+rate+2 by linarith only [d0,positive])
    nlinarith only [eq,room,impossible]

/-- If successive relative volumes grow by at most L and the label density
pays for that spacing, an adjacent pair straddling r/(1-r) has the required
lower occupancy. No regular spacing of the heights is assumed. -/
theorem bracket_budget_barrier {d r u v L : ℝ} (d0 : 0 ≤ d) (r1 : r ≤ 1)
    (u0 : 0 ≤ u) (spacing : 1 ≤ L) (target : d*L ≤ r)
    (next : v ≤ L*u) (cross : r ≤ (1-r)*v)
    (pair : u ≤ 1-r ∨ 2*r*(1+u) ≤ 1+r) : d ≤ rate := by
  have dL := mul_le_mul_of_nonneg_left spacing d0
  have dr : d ≤ r := by nlinarith only [dL,target]
  have dense : d ≤ (1-r)*u := by
    by_contra! small
    have multiplied := mul_lt_mul_of_pos_right small (show 0<L by linarith only [spacing])
    have right := mul_le_mul_of_nonneg_left next (sub_nonneg.mpr r1)
    nlinarith only [target,cross,right,multiplied]
  exact pair_budget_barrier d0 dr r1 u0 dense pair

/-- At label rate at most a half, the same crossing yields a strict
quantitative price for spacing the active volumes by L. -/
theorem spacing_tradeoff {d r u v L : ℝ} (d0 : 0 ≤ d) (half : r ≤ 1/2)
    (spacing : 1 ≤ L) (target : d*L ≤ r)
    (next : v ≤ L*u) (cross : r ≤ (1-r)*v)
    (pair : u ≤ 1-r ∨ 2*r*(1+u) ≤ 1+r) :
    d*(L+Real.sqrt (2*L)) ≤ 1 := by
  have dL := mul_le_mul_of_nonneg_left spacing d0
  have r0 : 0 ≤ r := by nlinarith only [d0,dL,target]
  have r1 : r ≤ 1 := by linarith only [half]
  have dense : d ≤ (1-r)*u := by
    by_contra! small
    have multiplied := mul_lt_mul_of_pos_right small (show 0<L by linarith only [spacing])
    have right := mul_le_mul_of_nonneg_left next (sub_nonneg.mpr r1)
    nlinarith only [target,cross,right,multiplied]
  have counted : 2*r*u ≤ 1-r := by
    rcases pair with small | fits
    · have product := mul_nonneg (show 0 ≤ 1-2*r by linarith only [half]) (sub_nonneg.mpr r1)
      have allowed := mul_le_mul_of_nonneg_left small (show 0 ≤ 2*r by linarith only [r0])
      nlinarith only [allowed,product]
    · nlinarith only [fits]
  have a := mul_le_mul_of_nonneg_left dense (show 0 ≤ 2*r by linarith only [r0])
  have b := mul_le_mul_of_nonneg_left counted (sub_nonneg.mpr r1)
  have c := mul_le_mul_of_nonneg_right target d0
  have mono : 1-r ≤ 1-d*L := by linarith only [target]
  have square := mul_le_mul mono mono (sub_nonneg.mpr r1) (by linarith only [target,r1])
  have squared : (2*L)*d^2 ≤ (1-d*L)^2 := by nlinarith only [a,b,c,square]
  have root := Real.sq_sqrt (show 0 ≤ 2*L by linarith only [spacing])
  have scaled := congrArg (fun x : ℝ => x*d^2) root
  have nonneg : 0 ≤ 1-d*L := by linarith only [target,r1]
  by_contra! exceeds
  have loss : 1-d*L < d*Real.sqrt (2*L) := by nlinarith only [exceeds]
  have wrong := mul_pos (sub_pos.mpr loss)
    (show 0 < d*Real.sqrt (2*L)+(1-d*L) by linarith only [loss,nonneg])
  nlinarith only [wrong,scaled,squared]

private theorem first_crossing (v : ℕ → ℝ) (r : ℝ) (start : (1-r)*v 0 ≤ r)
    (above : ∃ n, r < (1-r)*v n) :
    ∃ j, (1-r)*v j ≤ r ∧ r < (1-r)*v (j+1) := by
  classical
  let n := Nat.find above
  have finalAt : r < (1-r)*v n := Nat.find_spec above
  have pos : n ≠ 0 := by intro zero; rw [zero] at finalAt; linarith
  have prior : ¬ r < (1-r)*v (n-1) := Nat.find_min above (show n-1<n by omega)
  exact ⟨n-1,le_of_not_gt prior,by rwa [show n-1+1=n by omega]⟩

/-- Irregular thinning of the active volumes obeys the same barrier when the
only available certificate at the crossing row is emptiness or the crude
volume estimate. Stronger arithmetic cancellation is outside these hypotheses. -/
theorem active_scale_barrier (v : ℕ → ℝ) {d r L : ℝ} (d0 : 0 ≤ d) (r1 : r ≤ 1)
    (nonnegative : ∀ j, 0 ≤ v j) (spacing : 1 ≤ L)
    (growth : ∀ j, v (j+1) ≤ L * v j) (target : d*L ≤ r)
    (start : (1-r)*v 0 ≤ r) (above : ∃ n, r < (1-r)*v n)
    (fits : ∀ j, (1-r)*v j ≤ r → r < (1-r)*v (j+1) →
        v j ≤ 1-r ∨ 2*r*(1+v j) ≤ 1+r) : d ≤ rate := by
  obtain ⟨j,lo,hi⟩ := first_crossing v r start above
  exact bracket_budget_barrier d0 r1 (nonnegative j) spacing target (growth j)
    hi.le (fits j lo hi)

end DenseSidon.MixedRadix.E39ActiveScales
#print axioms DenseSidon.MixedRadix.E39ActiveScales.pair_budget_barrier
#print axioms DenseSidon.MixedRadix.E39ActiveScales.bracket_budget_barrier
#print axioms DenseSidon.MixedRadix.E39ActiveScales.spacing_tradeoff
#print axioms DenseSidon.MixedRadix.E39ActiveScales.active_scale_barrier
