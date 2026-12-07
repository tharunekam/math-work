import WilsonQuantizedCells
import WilsonPartitionLower

namespace W9061591.WilsonQuantization
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy
open scoped BigOperators

private noncomputable def tr {g : GaugeGroup} (u : g.image) : ℂ := u.val.val.trace

theorem trace_change {g : GaugeGroup} (u v a b : g.image) {δ : ℝ}
    (h : ∀ i j, ‖a.val.val i j-b.val.val i j‖ ≤ δ) :
    ‖tr ((u*a)*v)-tr ((u*b)*v)‖ ≤ ((g.n+1 : ℕ) : ℝ)^2*δ := by
  let X := a.val.val-b.val.val
  let V := (v*u).val.val
  have algebra : tr ((u*a)*v)-tr ((u*b)*v) = (V*X).trace := by
    calc
      _ = (u.val.val*(a.val.val-b.val.val)*v.val.val).trace := by
        change (u.val.val*a.val.val*v.val.val).trace - (u.val.val*b.val.val*v.val.val).trace = _
        rw [mul_sub,sub_mul,Matrix.trace_sub]
      _ = _ := by
        rw [Matrix.trace_mul_comm (u.val.val*(a.val.val-b.val.val)) v.val.val,← mul_assoc]
        rfl
  rw [algebra]
  calc
    ‖(V*X).trace‖ ≤ ∑ i, ‖(V*X) i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (g.n+1), ∑ _j : Fin (g.n+1), δ := by
      apply Finset.sum_le_sum
      intro i _
      rw [Matrix.mul_apply]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (entry_norm_bound_of_unitary (v*u).val.property i j) (norm_nonneg _)).trans
        (by simpa only [one_mul, X, Matrix.sub_apply] using h j i)
    _ = _ := by simp [pow_two]; ring

theorem common_cell_action {g : GaugeGroup} {M : ℕ} (hM : 0 < M)
    (a b c d : g.image) (bc : code M b = code M c) (ad : code M a = code M d) :
    action (a*(b*(c⁻¹*d⁻¹))) ≤ 4*((g.n+1 : ℕ) : ℝ)/(M:ℝ) := by
  let D : ℝ := ((g.n+1 : ℕ) : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  let X := a*(b*(c⁻¹*d⁻¹))
  let Y := a*d⁻¹
  have h1 : ‖tr X-tr Y‖ ≤ D^2*(2/(M:ℝ)) := by
    simpa [X,Y,D,mul_assoc] using trace_change a (c⁻¹*d⁻¹) b c (entries_close hM bc)
  have h2 : ‖tr Y-tr (1 : g.image)‖ ≤ D^2*(2/(M:ℝ)) := by
    simpa [Y,D] using trace_change 1 d⁻¹ a d (entries_close hM ad)
  have whole : ‖tr X-tr (1:g.image)‖ ≤ 2*(D^2*(2/(M:ℝ))) := by
    calc
      _ = ‖(tr X-tr Y)+(tr Y-tr (1:g.image))‖ := by congr 1; abel
      _ ≤ ‖tr X-tr Y‖ + ‖tr Y-tr (1:g.image)‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [h1,h2]
  have identity : (tr (1 : g.image)).re = D := by
    change (1 : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ).trace.re = _
    simp [D]
  have diff : D-(tr X).re ≤ 2*(D^2*(2/(M:ℝ))) := by
    have hr := (Complex.abs_re_le_norm (tr X-tr (1:g.image))).trans whole
    rw [Complex.sub_re,identity] at hr
    linarith [(abs_le.mp hr).1]
  change 1-(tr X).re/D ≤ 4*D/(M:ℝ)
  rw [show (1:ℝ)-(tr X).re/D = (D-(tr X).re)/D by field_simp [hD.ne']]
  apply (div_le_iff₀ hD).mpr
  calc
    _ ≤ _ := diff
    _ = _ := by ring

end W9061591.WilsonQuantization
