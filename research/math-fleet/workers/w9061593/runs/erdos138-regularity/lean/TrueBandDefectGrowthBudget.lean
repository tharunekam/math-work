import Mathlib

namespace E138Regularity.PhysicalProbeSampling

/-- The actual ceiling and the full fourteenfold growth loss fit in a
fixed polynomial of the original positive graph energy parameter. -/
theorem true_band_defect_growth_budget {δ : ℝ} (dp : 0 < δ) (small : δ ≤ 1/32) :
    let τ := δ^4096*δ
    let N := ⌈16384/τ^8⌉₊
    (N:ℝ)*δ^32780 ≤ 1 ∧ ((N^14:ℕ):ℝ)*δ^458920 ≤ 1 := by
  intro τ N
  have d1 : δ ≤ 1 := by linarith
  have t : 0 < τ := mul_pos (pow_pos dp _) dp
  have ident : τ^8=δ^32776 := by
    change (δ^4096*δ)^8=δ^32776
    rw [←pow_succ,←pow_mul]
  have pd : 0 < δ^32776 := pow_pos dp _
  have pc : δ^32776 ≤ 1 := pow_le_one₀ dp.le d1
  have ceil : (N:ℝ) ≤ 16384/δ^32776+1 := by
    dsimp only [N]
    rw [ident]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have rough : (N:ℝ)*δ^32776 ≤ 16385 := by
    calc
      _ ≤ (16384/δ^32776+1)*δ^32776 := mul_le_mul_of_nonneg_right ceil pd.le
      _ = 16384+δ^32776 := by field_simp
      _ ≤ _ := by linarith
  have d4 : δ^4 ≤ (1/32:ℝ)^4 := pow_le_pow_left₀ dp.le small 4
  have n : (N:ℝ)*δ^32780 ≤ 1 := by
    calc
      _ = ((N:ℝ)*δ^32776)*δ^4 := by rw [mul_assoc,←pow_add]
      _ ≤ 16385*(1/32:ℝ)^4 := mul_le_mul rough d4 (pow_nonneg dp.le _) (by norm_num)
      _ ≤ _ := by norm_num
  have n14 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg dp.le _)) n 14
  refine ⟨n,?_⟩
  simpa only [Nat.cast_pow,mul_pow,←pow_mul,one_pow] using n14

/-- With the explicit selected intercept window, its retained mass pays
for the Fourier-stability error even after taking the eighth power. -/
theorem true_band_fourier_loss_budget {δ κ : ℝ} (dp : 0 < δ) (small : δ ≤ 1/32) :
    let τ := δ^4096*δ
    let N := ⌈16384/τ^8⌉₊
    let ε := δ^4194304
    let raw := (κ/4)*(τ/2)
    (1:ℝ)/(1024*(N^14:ℕ)) ≤ κ →
    δ^458922 ≤ κ ∧ δ^463100 ≤ raw ∧ 1024*ε ≤ raw^8 := by
  intro τ N ε raw mean
  have d1 : δ ≤ 1 := by linarith
  have tp : 0 < τ := mul_pos (pow_pos dp _) dp
  have npos : 0 < N := Nat.ceil_pos.mpr (div_pos (by norm_num) (pow_pos tp _))
  have den : 0 < (1024:ℝ)*((N^14:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (by decide : 0<1024) (pow_pos npos 14)
  have growth := (true_band_defect_growth_budget dp small).2
  change ((N^14:ℕ):ℝ)*δ^458920 ≤ 1 at growth
  have scale : 1024*δ^2 ≤ 1 := by
    nlinarith only [pow_le_pow_left₀ dp.le small 2]
  have k : δ^458922 ≤ κ := by
    apply le_trans _ mean
    apply (le_div_iff₀ den).mpr
    calc
      _ = (((N^14:ℕ):ℝ)*δ^458920)*(1024*δ^2) := by rw [show (458922:ℕ)=458920+2 by decide,pow_add]; ring
      _ ≤ 1*1 := mul_le_mul growth scale (by positivity) (by norm_num)
      _ = _ := one_mul _
  have first : δ^463020 ≤ raw := by
    have eight : δ ≤ 1/8 := by linarith
    calc
      _ = δ^458922*τ*δ := by
        dsimp only [τ]
        calc
          δ^463020 = δ^(458922+4097)*δ := pow_succ δ (458922+4097)
          _ = δ^458922*(δ^4096*δ)*δ := by rw [pow_add δ 458922 4097,pow_succ δ 4096]
      _ ≤ (κ*τ)*(1/8) := mul_le_mul (mul_le_mul_of_nonneg_right k tp.le) eight dp.le
        (mul_nonneg ((pow_pos dp _).le.trans k) tp.le)
      _ = _ := by dsimp only [raw]; ring
  have abs : δ^463100 ≤ raw :=
    (pow_le_pow_of_le_one dp.le d1 (by decide : (463020:ℕ) ≤ 463100)).trans first
  have eps : 1024*ε ≤ (δ^463100)^8 := by
    have shift : δ^4194304 ≤ δ^(463100*8+2) :=
      pow_le_pow_of_le_one dp.le d1 (by decide)
    have absorb : 1024*δ^2 ≤ 1 := scale
    calc
      _ ≤ 1024*δ^(463100*8+2) := mul_le_mul_of_nonneg_left shift (by norm_num)
      _ = δ^(463100*8)*(1024*δ^2) := by rw [pow_add]; ring
      _ ≤ δ^(463100*8)*1 := mul_le_mul_of_nonneg_left absorb (pow_nonneg dp.le _)
      _ = _ := by rw [mul_one,pow_mul]
  exact ⟨k,abs,eps.trans (pow_le_pow_left₀ (pow_nonneg dp.le _) abs 8)⟩

end E138Regularity.PhysicalProbeSampling
