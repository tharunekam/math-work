import CommonFrequencyDomain
import UniformOriginalPlanarDensityPowers

namespace E138Regularity.Higher
open E138Regularity.PhysicalProbeSampling

private theorem fourth_cube_coordinate_cost {z μ : ℝ} (zp : 0<z) (zh : z≤1/2)
    (m : ℕ) (hm : z^m≤μ) :
    z^((m+1)*1063+292) ≤ coordinateMass μ z := by
  have zu : z≤1 := zh.trans (by norm_num)
  have half : z^(m+1)≤μ/2 := by
    simpa only [pow_one] using original_density_cost_div zp.le zh hm 1
  have low : z^(m+1)≤z := by
    simpa only [pow_one] using pow_le_pow_of_le_one zp.le zu (by omega : 1≤m+1)
  have amp := original_density_cost_pow zp.le (le_min low half) 1062
  have prod := original_density_cost_mul zp.le half amp
  have paid := original_density_cost_div zp.le zh prod 292
  rw [show m+1+(m+1)*1062=(m+1)*1063 by omega] at paid
  apply paid.trans
  unfold coordinateMass
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_left ((pow_nonneg zp.le _).trans prod) (by positivity) (by norm_num)

/-- Two separate sixth-Freiman restrictions of a genuine U4 selector
lose only a fixed power of the input cube energy. -/
theorem fourth_cube_both_direction_density {α : ℝ} (ap : 0<α) (au : α≤1) :
    (α/2)^2571689≤min 1 (trimmedMass (α/2) (α/2) 2) := by
  let z := α/2
  have zp : 0<z := div_pos ap (by norm_num)
  have zh : z≤1/2 := div_le_div_of_nonneg_right au (by norm_num)
  have initial : z^1≤z := by simp only [pow_one,le_refl]
  have first := fourth_cube_coordinate_cost zp zh 1 initial
  have second := fourth_cube_coordinate_cost zp zh 2418 first
  exact le_min (pow_le_one₀ zp.le (zh.trans (by norm_num))) second

/-- Explicit Fourier mass retained on a single original planar model
after the two genuine sixth-Freiman restrictions, the positive marked
chart extraction and the original alternative-label average. -/
theorem fourth_cube_original_model_gain {α η : ℝ} (ap : 0<α) (au : α≤1) (ep : 0<η)
    (floor : ((min 1 (trimmedMass (α/2) (α/2) 2))/2)^91224344731≤η) :
    (α/2)^938402940405061582≤((α/2)*(η/192))/(8192/η^3) := by
  let z := α/2
  have zp : 0<z := div_pos ap (by norm_num)
  have zh : z≤1/2 := div_le_div_of_nonneg_right au (by norm_num)
  have d := fourth_cube_both_direction_density ap au
  have half : z^2571690≤min 1 (trimmedMass (α/2) (α/2) 2)/2 := by
    simpa only [pow_one] using original_density_cost_div zp.le zh d 1
  have eh := (original_density_cost_pow zp.le half 91224344731).trans floor
  have q := original_density_cost_pow zp.le eh 4
  have prod := original_density_cost_mul zp.le (show z^1≤z by simp) q
  have paid := original_density_cost_div zp.le zh prod 21
  apply paid.trans
  change z*η^4/(2:ℝ)^21≤(z*(η/192))/(8192/η^3)
  rw [show (z*(η/192))/(8192/η^3)=z*η^4/1572864 by field_simp [ep.ne']; ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by norm_num)

end E138Regularity.Higher
