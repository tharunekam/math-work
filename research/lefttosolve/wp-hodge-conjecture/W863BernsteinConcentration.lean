import W863BernsteinMoments
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! Concentration of the barycentric empirical point in the full simplex metric. -/

namespace W863BernsteinMoments

open OMA.S_wp_hodge_conjecture W863Bernstein
open scoped BigOperators

/-- Total word weight outside an open ball. Summing the exact coordinate
variances gives a dimension-independent bound, including on the boundary. -/
theorem far_weight {d m : ℕ} (hm : 0 < m) (x : BarySimplex d) {δ : ℝ} (hδ : 0 < δ) :
    (∑ w ∈ (Finset.univ : Finset (Fin m → Fin (d+1))).filter
      (fun w => δ ≤ dist (node hm w) x), weight x w) ≤ 1 / ((m : ℝ) * δ^2) := by
  classical
  let far := (Finset.univ : Finset (Fin m → Fin (d+1))).filter (fun w => δ ≤ dist (node hm w) x)
  let err (w : Fin m → Fin (d+1)) := ∑ i, ((node hm w).val i - x.val i)^2
  have hfar {w} (hw : w ∈ far) : δ^2 ≤ err w := by
    have h : δ ≤ dist (node hm w).val x.val := (Finset.mem_filter.mp hw).2
    obtain ⟨i, hi⟩ : ∃ i, δ ≤ dist ((node hm w).val i) (x.val i) := by
      by_contra! hn
      exact (not_lt_of_ge h) ((dist_pi_lt_iff hδ).2 hn)
    rw [Real.dist_eq] at hi
    calc
      δ^2 ≤ |(node hm w).val i - x.val i|^2 := by gcongr
      _ = ((node hm w).val i - x.val i)^2 := sq_abs _
      _ ≤ err w := Finset.single_le_sum (fun a _ => sq_nonneg ((node hm w).val a - x.val a))
        (Finset.mem_univ i)
  have pos : (0 : ℝ) < m := by exact_mod_cast hm
  change (∑ w ∈ far, weight x w) ≤ _
  rw [← div_div]
  apply (le_div_iff₀ (sq_pos_of_pos hδ)).2
  calc
    (∑ w ∈ far, weight x w) * δ^2 = ∑ w ∈ far, weight x w * δ^2 := Finset.sum_mul _ _ _
    _ ≤ ∑ w ∈ far, weight x w * err w :=
      Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hfar hw) (weight_nonneg x w)
    _ ≤ ∑ w : Fin m → Fin (d+1), weight x w * err w :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun w _ _ => mul_nonneg (weight_nonneg x w) (Finset.sum_nonneg fun i _ => sq_nonneg _))
    _ = (1 - ∑ i, (x.val i)^2) / (m : ℝ) := total_variance hm x
    _ ≤ 1 / (m : ℝ) := div_le_div_of_nonneg_right
      (sub_le_self _ (Finset.sum_nonneg fun i _ => sq_nonneg _)) pos.le

end W863BernsteinMoments
