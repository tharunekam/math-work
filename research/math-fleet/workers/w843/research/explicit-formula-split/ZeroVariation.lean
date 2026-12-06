import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2
import DensityTail

namespace Fleet687.ExplicitSplit

open Filter

/-- The density estimate, zero-free strip and finite explicit formula bound the oscillatory
zero-sum variation. The height is the midpoint choice in the uniform window theorem. -/
theorem zero_variation : OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2.H2 := by
  have bound := È.w843_window_with_zero_sum (θ := 5/8) (A₀ := 133/50)
    (by norm_num) (by norm_num) Ì.ao5 (by norm_num) É.w843_density_exact Â.ar6
  have choose : (1:ℝ)-(1-1/max ((133:ℝ)/50) 2+5/8)/2 = 799/2128 := by norm_num
  filter_upwards [bound] with n pair
  simpa only [choose] using pair.2

#print axioms zero_variation

end Fleet687.ExplicitSplit
