import UniformOriginalPlanarSeed

namespace E138Regularity.PhysicalProbeSampling

theorem original_density_cost_mul {z x y : ℝ} {a b : ℕ} (hz : 0≤z) (hx : z^a≤x) (hy : z^b≤y) :
    z^(a+b)≤x*y := by
  rw [pow_add]
  exact mul_le_mul hx hy (pow_nonneg hz _) ((pow_nonneg hz _).trans hx)

theorem original_density_cost_pow {z x : ℝ} {a : ℕ} (hz : 0≤z) (h : z^a≤x) (n : ℕ) :
    z^(a*n)≤x^n := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg hz _) h _

theorem original_density_cost_div {z x : ℝ} {a : ℕ} (hz : 0≤z) (cap : z≤1/2) (h : z^a≤x) (n : ℕ) :
    z^(a+n)≤x/(2:ℝ)^n := by
  have half := pow_le_pow_left₀ hz cap n
  have paid := original_density_cost_mul hz h half
  simpa only [div_pow,one_pow,div_eq_mul_inv,one_mul] using paid

private theorem planar_ceiling_width_floor {τ : ℝ} (positive : 0<τ) (unit : τ≤1) :
    let N := ⌈16384/τ^8⌉₊
    τ^112/(2:ℝ)^220≤1/(1024*((N^14:ℕ):ℝ)) := by
  intro N
  have pos : 0<τ^8 := pow_pos positive _
  have one : τ^8≤1 := pow_le_one₀ positive.le unit
  have bound : (N:ℝ)*τ^8≤32768 := calc
    _ ≤ (16384/τ^8+1)*τ^8 := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (by positivity : (0:ℝ)≤16384/τ^8)).le pos.le
    _ = 16384+τ^8 := by field_simp
    _ ≤ 32768 := by linarith only [one]
  have npos : 0<N := Nat.ceil_pos.mpr (div_pos (by norm_num) pos)
  have power := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) pos.le) bound 14
  rw [mul_pow,←pow_mul] at power
  have nr : 0<(N:ℝ) := by exact_mod_cast npos
  push_cast
  apply (le_div_iff₀ (by positivity)).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2^220)).mpr
  nlinarith only [power]

/-- The physical radius and the actual marked-site density parameter
in the uniform sparse planar construction admit explicit power-law
lower bounds in the original density. -/
theorem uniform_original_planar_density_powers (d : ℝ) (dp : 0<d) (du : d≤1) :
    let z := d/2
    let μ := d^2
    let e := (μ/4)^4*(μ/4)^4
    let β := e^2/32
    let τ := β^4096*β
    let N := ⌈16384/τ^8⌉₊
    let κ := (1:ℝ)/(1024*((N^14:ℕ):ℝ))
    let r := (κ/4)*(τ/2)
    let a := (3*κ/8)*((β^8192/4)*(μ/2))
    let Γ := (e/16)^4096*(r^2/128)^2
    let amp := trueGeneratorMass Γ (a/4) 1
    let η := min (amp/4) ((r/2)*a/8)
    z^17129780≤r ∧ z^17281300≤a ∧ z^91224344731≤η := by
  intro z μ e β τ N κ r a Γ amp η
  have zp : 0<z := div_pos dp (by norm_num)
  have zh : z≤1/2 := div_le_div_of_nonneg_right du (by norm_num)
  have z1 : z≤1 := zh.trans (by norm_num)
  have heq : z^16=e := by dsimp only [z,e,μ]; ring
  have he : z^16≤e := heq.le
  have ep : 0<e := (pow_pos zp _).trans_le he
  have eu : e≤1 := heq ▸ pow_le_one₀ zp.le z1
  have hb : z^37≤β := by
    convert original_density_cost_div zp.le zh (original_density_cost_pow zp.le he 2) 5 using 1 <;> norm_num [β]
  have bp : 0<β := (pow_pos zp _).trans_le hb
  have bu : β≤1 := by
    dsimp only [β]
    linarith only [pow_le_one₀ ep.le eu (n:=2)]
  have ht : z^151589≤τ := by
    exact original_density_cost_mul zp.le (original_density_cost_pow zp.le hb 4096) hb
  have tp : 0<τ := (pow_pos zp _).trans_le ht
  have tu : τ≤1 := by
    simpa only [one_mul] using mul_le_mul (pow_le_one₀ bp.le bu (n:=4096)) bu bp.le zero_le_one
  have hk : z^16978188≤κ := (original_density_cost_div zp.le zh (original_density_cost_pow zp.le ht 112) 220).trans
    (planar_ceiling_width_floor tp tu)
  have hr : z^17129780≤r := by
    convert original_density_cost_div zp.le zh (original_density_cost_mul zp.le hk ht) 3 using 1 <;> dsimp only [r] <;> ring
  have hm : z^2≤μ := pow_le_pow_left₀ zp.le (by dsimp only [z]; linarith only [dp]) 2
  have ha : z^17281300≤a := by
    have raw := original_density_cost_div zp.le zh (original_density_cost_mul zp.le (original_density_cost_mul zp.le hk (original_density_cost_pow zp.le hb 8192)) hm) 6
    apply raw.trans
    dsimp only [a]
    have nn := mul_nonneg (mul_nonneg ((pow_nonneg zp.le _).trans hk) (pow_nonneg bp.le 8192))
      ((pow_nonneg zp.le _).trans hm)
    nlinarith only [nn]
  have hg : z^68601054≤Γ := by
    convert original_density_cost_mul zp.le (original_density_cost_pow zp.le (original_density_cost_div zp.le zh he 4) 4096)
      (original_density_cost_pow zp.le (original_density_cost_div zp.le zh (original_density_cost_pow zp.le hr 2) 7) 2) using 1 <;> norm_num [Γ]
  have hc : z^((68601054+1)*1062+293)≤originalGeneratorCoefficient Γ := by
    have raw := original_density_cost_div zp.le zh (original_density_cost_pow zp.le (original_density_cost_div zp.le zh hg 1) 1062) 293
    apply raw.trans
    unfold originalGeneratorCoefficient
    norm_num only [pow_one]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    norm_num
  have hA : z^91224344729≤amp := by
    have prod := original_density_cost_mul zp.le hc (original_density_cost_pow zp.le (original_density_cost_div zp.le zh ha 2) 1063)
    simpa only [amp,true_generator_density_power,originalGeneratorDepth,Nat.zero_mul,Nat.zero_add,
      pow_one,show (2:ℝ)^2=4 by norm_num] using prod
  have large : z^91224344731≤amp/4 := by
    simpa only [show (2:ℝ)^2=4 by norm_num] using original_density_cost_div zp.le zh hA 2
  have small : z^34411084≤(r/2)*a/8 := by
    convert original_density_cost_div zp.le zh (original_density_cost_mul zp.le hr ha) 4 using 1 <;> ring
  exact ⟨hr,ha,le_min large ((pow_le_pow_of_le_one zp.le z1 (by decide : 34411084≤91224344731)).trans small)⟩

end E138Regularity.PhysicalProbeSampling
