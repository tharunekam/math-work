import WilsonQuantizedRate

namespace W9061591.WilsonQuantization
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory WilsonFreeEnergy

theorem mean_action_rate (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (l : ℕ+) (β : ℝ) (hβ : 1 ≤ β) :
    averageAction l β haar ≤
      (4*((g.n+1:ℕ):ℝ) + (4/3:ℝ)*((g.n+1:ℕ):ℝ)^2*Real.log (5*β))/β := by
  let M := ⌊β⌋₊+1
  let D : ℝ := ((g.n+1:ℕ):ℝ)
  have hp : 0 < β := by linarith
  have hM : 0 < M := Nat.succ_pos _
  have hmR : 0 < (M:ℝ) := by exact_mod_cast hM
  have hlo : β ≤ (M:ℝ) := by simpa [M] using (Nat.lt_floor_add_one β).le
  have hhi : (M:ℝ) ≤ β+1 := by simpa [M] using add_le_add_right (Nat.floor_le hp.le) (1:ℝ)
  have he : β*(4*D/(M:ℝ)) ≤ 4*D := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hmR).mpr
    simpa only [mul_comm β] using mul_le_mul_of_nonneg_left hlo (by dsimp [D]; positivity : 0 ≤ 4*D)
  have step := quantized_mean g haar M hM l β hp.le
  have hl : Real.log (2*(M:ℝ)+1) ≤ Real.log (5*β) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog := mul_le_mul_of_nonneg_left hl (show 0 ≤ (4/3:ℝ)*D^2 by positivity)
  apply (le_div_iff₀ hp).mpr
  rw [mul_comm]
  exact step.trans (add_le_add he hlog)

end W9061591.WilsonQuantization
