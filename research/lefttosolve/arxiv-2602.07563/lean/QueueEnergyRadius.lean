import Mathlib

noncomputable section
open scoped BigOperators
namespace WastlundQueueEnergyRadius

/-- A positive initial radius avoids divisions by zero even for a row whose
mean does not move. Its squared cost is only one extra unit divided by k. -/
def radius (k : ℕ) (e : ℕ → ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (1/(k:ℝ)+2500*∑ i ∈ Finset.range j, (e (i+1))^2)

theorem positive {k : ℕ} (hk : 0 < k) (e : ℕ → ℝ) (j : ℕ) : 0 < radius k e j := by
  unfold radius
  apply Real.sqrt_pos.mpr
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  positivity

theorem squared {k : ℕ} (hk : 0 < k) (e : ℕ → ℝ) (j : ℕ) :
    (radius k e j)^2=1/(k:ℝ)+2500*∑ i ∈ Finset.range j, (e (i+1))^2 := by
  unfold radius
  rw [Real.sq_sqrt (by positivity)]

theorem step {k : ℕ} (hk : 0 < k) (e : ℕ → ℝ) (j : ℕ) :
    (radius k e (j+1))^2=(radius k e j)^2+2500*(e (j+1))^2 := by
  rw [squared hk,squared hk,Finset.sum_range_succ]
  ring

theorem local_bounds (a b e : ℝ) (ha : 0≤a) (hb : 0<b) (he : 0≤e)
    (hsq : b^2=a^2+2500*e^2) (d : ℕ) (hd : 2≤d) :
    a≤b ∧ e/b≤1/50 ∧ (a/b)^d ≤ 1-2500*(e/b)^2 := by
  have hab : a≤b := le_of_sq_le_sq (by nlinarith [sq_nonneg e]) hb.le
  have he50 : 50*e≤b := le_of_sq_le_sq (by nlinarith [sq_nonneg a]) hb.le
  have eta : e/b≤1/50 := (div_le_iff₀ hb).mpr (by linarith)
  refine ⟨hab,eta,?_⟩
  have hratio : a/b ≤ 1 := (div_le_one hb).mpr hab
  have h0 : 0≤a/b := div_nonneg ha hb.le
  have hid : (a/b)^2=1-2500*(e/b)^2 := by
    field_simp [hb.ne']
    linear_combination -hsq
  rw [←hid]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [pow_add]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ h0 hratio)

theorem terminal_size {k : ℕ} (hk : 0 < k) (e : ℕ → ℝ)
    (he : (∑ i ∈ Finset.range k, (e (i+1))^2) ≤ 8000/(k:ℝ)) :
    radius k e k*Real.sqrt (k:ℝ) ≤ 4500 := by
  have hpos : (0:ℝ)<k := by exact_mod_cast hk
  have hs := (le_div_iff₀ hpos).mp he
  have h2 : (radius k e k*Real.sqrt (k:ℝ))^2 ≤ (4500:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt hpos.le,squared hk,add_mul,div_mul_cancel₀ _ hpos.ne']
    linarith
  exact le_of_sq_le_sq h2 (by norm_num)

theorem terminal {k : ℕ} (hk : 0 < k) (e : ℕ → ℝ) (r : ℂ) (w : ℝ)
    (hw : 0≤w) (hsmall : 18000*Real.sqrt (k:ℝ)*w≤1)
    (hm : ‖r‖/(k:ℝ)≤e k)
    (he : (∑ i ∈ Finset.range k, (e (i+1))^2) ≤ 8000/(k:ℝ)) :
    1+(w:ℂ)*r ≠ 0 ∧ (k:ℝ)*‖(w:ℂ)/(1+(w:ℂ)*r)‖*radius k e k ≤ 1/2 := by
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  let K := Real.sqrt (k:ℝ)
  have hK : 0<K := Real.sqrt_pos.mpr hk'
  have hK2 : K*K=k := by dsimp [K]; rw [←sq,Real.sq_sqrt hk'.le]
  have hmem : k-1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have hl := Finset.single_le_sum (f:=fun i : ℕ => (e (i+1))^2)
    (fun i _ => sq_nonneg _) hmem
  rw [show k-1+1=k by omega] at hl
  have h0 : 0≤e k := (div_nonneg (norm_nonneg _) hk'.le).trans hm
  have hnorm : ‖r‖ ≤ e k*(k:ℝ) := (div_le_iff₀ hk').mp hm
  have hES : e k*K≤90 := by
    apply le_of_sq_le_sq _ (by norm_num : (0:ℝ)≤90)
    have es := (le_div_iff₀ hk').mp (hl.trans he)
    rw [mul_pow,sq K,hK2]
    linarith
  have hwr : w*‖r‖≤1/2 := by
    have h1 := mul_le_mul_of_nonneg_left hnorm hw
    have h2 := mul_le_mul_of_nonneg_left hES (mul_nonneg hw hK.le)
    change 18000*K*w≤1 at hsmall
    rw [←hK2] at h1
    nlinarith only [h1,h2,hsmall]
  have hlower : 1/2 ≤ ‖1+(w:ℂ)*r‖ := by
    have h := norm_sub_le (1+(w:ℂ)*r) ((w:ℂ)*r)
    rw [add_sub_cancel_right,norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw] at h
    linarith
  have hden : 0 < ‖1+(w:ℂ)*r‖ := by linarith
  refine ⟨norm_pos_iff.mp hden,?_⟩
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
  have hdiv : w/‖1+(w:ℂ)*r‖≤2*w := (div_le_iff₀ hden).mpr (by nlinarith [mul_le_mul_of_nonneg_left hlower hw])
  have hsize := terminal_size hk e he
  change radius k e k*K ≤ 4500 at hsize
  change 18000*K*w ≤ 1 at hsmall
  have h1 := mul_le_mul_of_nonneg_left hdiv hk'.le
  have h2 := mul_le_mul_of_nonneg_right h1 (positive hk e k).le
  have h3 := mul_le_mul_of_nonneg_left hsize (by positivity : 0≤2*K*w)
  rw [←hK2] at h2 ⊢
  nlinarith only [h2,h3,hsmall]

end WastlundQueueEnergyRadius
