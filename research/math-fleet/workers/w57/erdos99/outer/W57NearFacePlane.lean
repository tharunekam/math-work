import W57HalfLens
import W57NearUnitPlane

open Set Metric MeasureTheory
open scoped ENNReal BigOperators
namespace W57.NearUnitLens

theorem plane_five_halves (x : ℕ → EuclideanSpace ℝ (Fin 2)) {n : ℕ}
    (hn : 0 < n) {D : ℝ} (hD : 160 ≤ D)
    (hsep : ∀ j < n, ∀ i < j, 1 ≤ dist (x i) (x j))
    (hdiam : ∀ i < n, ∀ j < n, dist (x i) (x j) ≤ D)
    (hdensity : Real.pi*D^2 ≤ 2*Real.sqrt 3*(n:ℝ))
    (hplan : pairCount n (fun i j => dist (x i) (x j) < 2*radius) ≤ 3*(n:ℝ)) :
    (5/2 : ℝ)*(n:ℝ) < pairCount n (fun i j => dist (x i) (x j) ≤ 1+8/D) := by
  have hpos : 0 < D := by linarith
  have ht : 8/D ≤ 1/20 := (div_le_iff₀ hpos).mpr (by linarith)
  have hr : (21/20 : ℝ) ≤ 2*radius := by
    unfold radius
    have hs : (63/40 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hc : 1+8/D ≤ 2*radius := by linarith
  have he := lens_difference (8/D)
  rw [lens_one] at he
  have hfar : 0 ≤ unitLens-lensDrop (8/D) := by linarith only [he,lens_nonneg hc]
  have harea := area_of_pair_bounds volume (fun i => ball (x i) radius)
    (fun _ => measurableSet_ball) (fun _ => measure_ball_lt_top.ne) n
    (fun i j => dist (x i) (x j) ≤ 1+8/D) (fun i j => dist (x i) (x j) < 2*radius) (8/D)
    (fun i _ => plane_disk_area (x i)) hplan hfar
    (fun j hj i hi => plane_pair_cost (x i) (x j) (hsep j hj i hi) hc)
  apply five_halves_edges hD (by exact_mod_cast hn)
  exact normalized_budget hpos.le hdensity
    (harea.trans (plane_union_ceiling x hn hpos.le hdiam))


#print axioms plane_five_halves
end W57.NearUnitLens
