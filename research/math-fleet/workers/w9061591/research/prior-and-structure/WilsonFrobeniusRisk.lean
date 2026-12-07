import WilsonFrobenius
import WilsonFamilyRate

namespace W9061591.WilsonQuantization
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonGeometry WilsonFreeEnergy MeasureTheory Filter
open scoped Matrix.Norms.Frobenius

theorem plaquette_frobenius_risk {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    (l : ℕ+) (β : ℝ) (hβ : 1 ≤ β) (x : Site l) (d : Directions) :
    ∫ U, ‖(plaquette U x d.val.1 d.val.2).val.val-1‖^2 ∂wilsonLaw g l β haar ≤
      12*((g.n+1:ℕ):ℝ)*((4*((g.n+1:ℕ):ℝ)+(4/3:ℝ)*((g.n+1:ℕ):ℝ)^2*Real.log (5*β))/β) := by
  let D : ℝ := ((g.n+1:ℕ):ℝ)
  let K := (4*D+(4/3:ℝ)*D^2*Real.log (5*β))/β
  simp_rw [frobenius_action]
  rw [integral_const_mul]
  calc
    _ ≤ (2*D)*(6*averageAction l β haar) :=
      mul_le_mul_of_nonneg_left (plaquette_action_bound β haar x d) (by dsimp [D]; positivity)
    _ ≤ (2*D)*(6*K) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [D]; positivity)
      exact mul_le_mul_of_nonneg_left (mean_action_rate g haar l β hβ) (by norm_num)
    _ = _ := by change (2*D)*(6*K)=12*D*K; ring

theorem frobenius_tail_rate {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    (l : ℕ+) (β : ℝ) (hβ : 1 ≤ β) (x : Site l) (d : Directions) {r : ℝ} (hr : 0 < r) :
    r^2*(wilsonLaw g l β haar).real {U | r ≤ ‖(plaquette U x d.val.1 d.val.2).val.val-1‖} ≤
      12*((g.n+1:ℕ):ℝ)*((4*((g.n+1:ℕ):ℝ)+(4/3:ℝ)*((g.n+1:ℕ):ℝ)^2*Real.log (5*β))/β) := by
  let D : ℝ := ((g.n+1:ℕ):ℝ)
  let η := r^2/(2*D)
  have hd : 0 < 2*D := by dsimp [D]; positivity
  have hη : 0 ≤ η := by dsimp [η]; positivity
  let μ := wilsonLaw g l β haar
  let P := fun U : Configuration g l => plaquette U x d.val.1 d.val.2
  have inc : {U | r ≤ ‖(P U).val.val-1‖} ⊆ {U | η ≤ action (P U)} := by
    intro U hU
    change r ≤ ‖(P U).val.val-1‖ at hU
    apply (div_le_iff₀ hd).mpr
    have h := pow_le_pow_left₀ hr.le hU 2
    rw [frobenius_action,mul_comm (2 * _)] at h
    exact h
  have small := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) inc) hη).trans
    (plaquette_tail_rate haar l β hβ x d η)
  have scaled := mul_le_mul_of_nonneg_left small hd.le
  dsimp only [η] at scaled
  have cancel : (2*D)*(r^2/(2*D))=r^2 := by field_simp [hd.ne']
  rw [← mul_assoc,cancel] at scaled
  convert scaled using 1 <;> ring

end W9061591.WilsonQuantization
