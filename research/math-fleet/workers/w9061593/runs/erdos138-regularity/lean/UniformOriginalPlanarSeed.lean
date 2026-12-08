import OriginalPlanarExtractionRounding
import ChooseOriginalScalarWindow

namespace E138Regularity.PhysicalProbeSampling

/-- The direction mass, true spectral coefficient, retained site
density and physical Bohr radius all have host-independent lower
bounds computed solely from the original planar density d. -/
theorem uniform_original_planar_seed (d : ℝ) (dp : 0<d) (du : d≤1) :
    let μ := d^2
    let α := μ/4
    let e := α^4*α^4
    let β := e^2/32
    let τ := β^4096*β
    let ε := β^4194304
    let N := ⌈16384/τ^8⌉₊
    let κ₀ := (1:ℝ)/(1024*((N^14:ℕ):ℝ))
    let r₀ := (κ₀/4)*(τ/2)
    let a₀ := (3*κ₀/8)*((β^8192/4)*(μ/2))
    let b₀ := r₀/2
    let Γ₀ := (e/16)^4096*(r₀^2/128)^2
    let amp := trueGeneratorMass Γ₀ (a₀/4) 1
    let η := min (amp/4) (b₀*a₀/8)
    0<r₀ ∧ 0<a₀ ∧ 0<η ∧ ∀ p : ℕ, 0<p → 1024*N^14≤p → 4≤a₀*(p:ℝ) → 1≤η*(p:ℝ) →
      let L := p/(512*N^14)
      let κ := (L:ℝ)/p
      let radius := (κ/4)*(τ/2)
      let b := (1-8*ε)*radius*p
      let a := (3*κ/8)*((β^8192/4)*(μ/2)*(p:ℝ))
      r₀≤radius ∧ 0≤b ∧ ∃ T v u : ℕ, 0<T ∧ 0<v ∧ 0<u ∧
        (v:ℝ)≤trueGeneratorMass ((e/16)^4096*(radius^2/128)^2) ((T:ℝ)/p) 1*p ∧
        (u:ℝ)≤b*(a-T) ∧ η*(p:ℝ)≤v ∧ η*(p:ℝ)*p≤u := by
  intro μ α e β τ ε N κ₀ r₀ a₀ b₀ Γ₀ amp η
  have μp : 0<μ := pow_pos dp _
  have μ1 : μ≤1 := pow_le_one₀ dp.le du
  have αp : 0<α := div_pos μp (by norm_num)
  have α1 : α≤1 := by dsimp only [α]; linarith only [μ1]
  have ep : 0<e := mul_pos (pow_pos αp _) (pow_pos αp _)
  have e1 : e≤1 := by
    simpa only [mul_one] using mul_le_mul (pow_le_one₀ αp.le α1 (n:=4))
      (pow_le_one₀ αp.le α1 (n:=4)) (by positivity) zero_le_one
  have βp : 0<β := div_pos (pow_pos ep _) (by norm_num)
  have βcap : β≤1/32 := div_le_div_of_nonneg_right (pow_le_one₀ ep.le e1) (by norm_num)
  have β1 : β≤1 := βcap.trans (by norm_num)
  have εcap : ε≤1/32 := calc
    _ = β^4194303*β := pow_succ _ _
    _ ≤ 1*β := mul_le_mul_of_nonneg_right (pow_le_one₀ βp.le β1) βp.le
    _ ≤ _ := by simpa only [one_mul] using βcap
  have τp : 0<τ := mul_pos (pow_pos βp _) βp
  have np : 0<N := Nat.ceil_pos.mpr (div_pos (by norm_num) (pow_pos τp _))
  have n14 : 0<((N^14:ℕ):ℝ) := by exact_mod_cast pow_pos np 14
  have κp : 0<κ₀ := by dsimp only [κ₀]; positivity
  have rp : 0<r₀ := by dsimp only [r₀]; positivity
  have ap : 0<a₀ := by dsimp only [a₀]; positivity
  have bp : 0<b₀ := div_pos rp (by norm_num)
  have gp : 0<Γ₀ := by dsimp only [Γ₀]; positivity
  have ampPos : 0<amp := true_generator_mass_pos gp (by positivity : 0<a₀/4) _
  have ηp : 0<η := lt_min (by positivity) (by positivity)
  refine ⟨rp,ap,ηp,?_⟩
  intro p pp large aRoom eRoom L κ radius b a
  have pr : 0<(p:ℝ) := by exact_mod_cast pp
  have κfloor : κ₀≤κ := (choose_original_scalar_window (pow_pos np 14) large).2.2.2
  have rfloor : r₀≤radius := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right κfloor (by norm_num)) (by positivity)
  have positive : 0<radius := rp.trans_le rfloor
  have half : (1:ℝ)/2≤1-8*ε := by linarith only [εcap]
  have bfloor : b₀*(p:ℝ)≤b := by
    apply mul_le_mul_of_nonneg_right _ pr.le
    change r₀/2≤(1-8*ε)*radius
    simpa only [div_eq_mul_inv,one_mul,mul_comm r₀] using
      mul_le_mul half rfloor rp.le ((by norm_num : (0:ℝ)≤1/2).trans half)
  have apref := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left κfloor (by norm_num : (0:ℝ)≤3)) (by norm_num : (0:ℝ)≤8))
    (show 0≤(β^8192/4)*(μ/2) by positivity)
  have afloor : a₀*(p:ℝ)≤a := by
    simpa only [a₀,a,mul_assoc] using mul_le_mul_of_nonneg_right apref pr.le
  have gfloor : Γ₀≤(e/16)^4096*(radius^2/128)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ rp.le rfloor 2) (by norm_num)) 2) (by positivity)
  have chosen := original_planar_extraction_rounding p pp a₀ b₀ Γ₀ a b
    ((e/16)^4096*(radius^2/128)^2) ap bp gp afloor bfloor gfloor aRoom eRoom
  exact ⟨rfloor,(mul_pos bp pr).le.trans bfloor,chosen.2⟩

end E138Regularity.PhysicalProbeSampling
