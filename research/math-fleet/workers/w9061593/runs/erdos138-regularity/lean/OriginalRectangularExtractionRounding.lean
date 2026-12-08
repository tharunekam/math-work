import OriginalPlanarExtractionRounding

namespace E138Regularity.PhysicalProbeSampling

/-- Round the number of original direction tuples and physical marked sites simultaneously when the transverse space and height space have different cardinalities. The number of genuine coordinate trimmings is arbitrary. -/
theorem original_rectangular_extraction_rounding (p y k : ℕ) (pp : 0<p) (yp : 0<y)
    (a₀ b₀ Γ₀ a b Γ : ℝ) (ap : 0<a₀) (bp : 0<b₀) (gp : 0<Γ₀)
    (aFloor : a₀*(p:ℝ)≤a) (bFloor : b₀*(y:ℝ)≤b) (gFloor : Γ₀≤Γ) :
    let amp := trueGeneratorMass Γ₀ (a₀/4) k
    let η := min (amp/4) (b₀*a₀/8)
    4≤a₀*(p:ℝ) → 1≤η*(p:ℝ) →
    0<η ∧ ∃ T v u : ℕ, 0<T ∧ 0<v ∧ 0<u ∧
      (v:ℝ)≤trueGeneratorMass Γ ((T:ℝ)/p) k*p ∧
      (u:ℝ)≤b*(a-T) ∧ η*(p:ℝ)≤v ∧ η*(p:ℝ)*y≤u := by
  intro amp η aRoom eRoom
  let T := ⌊a₀*(p:ℝ)/2⌋₊
  let v := ⌊2*η*(p:ℝ)⌋₊
  let u := ⌊2*η*(p:ℝ)*y⌋₊
  have pr : 0<(p:ℝ) := by exact_mod_cast pp
  have yreal : 0<(y:ℝ) := by exact_mod_cast yp
  have p1 : 1≤(y:ℝ) := by exact_mod_cast yp
  have ampPos : 0<amp := true_generator_mass_pos gp (div_pos ap (by norm_num)) _
  have ep : 0<η := lt_min (by positivity) (by positivity)
  have λv : η≤amp/4 := min_le_left _ _
  have λu : η≤b₀*a₀/8 := min_le_right _ _
  have eRoom₂ : 1≤η*(p:ℝ)*y := eRoom.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left p1 (by positivity : 0≤η*(p:ℝ)))
  have Tlow := Nat.lt_floor_add_one (a₀*(p:ℝ)/2)
  have Tup : (T:ℝ)≤a₀*(p:ℝ)/2 := Nat.floor_le (by positivity)
  have vlow := Nat.lt_floor_add_one (2*η*(p:ℝ))
  have vup : (v:ℝ)≤2*η*(p:ℝ) := Nat.floor_le (by positivity)
  have ulow := Nat.lt_floor_add_one (2*η*(p:ℝ)*y)
  have uup : (u:ℝ)≤2*η*(p:ℝ)*y := Nat.floor_le (by positivity)
  change a₀*(p:ℝ)/2<(T:ℝ)+1 at Tlow
  change 2*η*(p:ℝ)<(v:ℝ)+1 at vlow
  change 2*η*(p:ℝ)*y<(u:ℝ)+1 at ulow
  have ts : a₀*(p:ℝ)/4≤T := by linarith only [Tlow,aRoom]
  have vl : η*(p:ℝ)≤v := by linarith only [vlow,eRoom]
  have ul : η*(p:ℝ)*y≤u := by linarith only [ulow,eRoom₂]
  have tp : 0<T := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0<a₀*(p:ℝ)/4) ts)
  have vp : 0<v := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0<η*(p:ℝ)) vl)
  have up : 0<u := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0<η*(p:ℝ)*y) ul)
  have arg : a₀/4≤(T:ℝ)/p := (le_div_iff₀ pr).mpr (by linarith only [ts])
  have lifted := true_generator_density_mono gp (by positivity : 0<a₀/4) gFloor arg k
  have vcap : (v:ℝ)≤trueGeneratorMass Γ ((T:ℝ)/p) k*p := vup.trans
    (mul_le_mul_of_nonneg_right ((show 2*η≤amp by linarith only [λv,ampPos]).trans lifted) pr.le)
  have remain : a₀*(p:ℝ)/2≤a-T := by linarith only [aFloor,Tup]
  have pair := mul_le_mul bFloor remain (by positivity) ((mul_pos bp yreal).le.trans bFloor)
  have p2 : 0≤(p:ℝ)*(y:ℝ) := mul_nonneg pr.le yreal.le
  have carry := mul_le_mul_of_nonneg_right (show 2*η≤b₀*a₀/2 by
    nlinarith only [λu,mul_pos bp ap]) p2
  have ucap : (u:ℝ)≤b*(a-T) := by nlinarith only [uup,carry,pair]
  exact ⟨ep,T,v,u,tp,vp,up,vcap,ucap,vl,ul⟩

end E138Regularity.PhysicalProbeSampling
