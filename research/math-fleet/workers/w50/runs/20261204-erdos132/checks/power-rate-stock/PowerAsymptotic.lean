import PowerRate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Erdos132W50

open Filter OMA.S_erdos_132

/-- The polynomial rate proved by Jean-Félix M. on Factory's geometry
gives the catalogue's exact real-valued asymptotic statement. -/
theorem asymptotic_of_power_rate :
    Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop := by
  obtain ⟨c,hc,lower⟩ := RareDistanceRate.power_rate_247400
  have cast_top : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have power_top : Tendsto (fun n : ℕ => (n : ℝ) ^ (1/247400 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/247400)).comp cast_top
  exact tendsto_atTop_mono' atTop lower (power_top.const_mul_atTop hc)

end Erdos132W50

#print axioms RareDistanceRate.power_rate_247400
#print axioms Erdos132W50.asymptotic_of_power_rate
