import W34UpstreamBridge

/-! # Exact reduction of Erdős 241 to a uniform cubic upper bound for individual integer B3 sets -/

open Filter
open scoped Asymptotics

namespace W34IntervalRoot

open W34B3 W34Maximum W34UpstreamBridge

noncomputable def radius (N : ℕ) : ℝ := (N:ℝ)^((1:ℝ)/3)

theorem radius_cube (N : ℕ) : radius N ^ 3=(N:ℝ) := by
  unfold radius
  rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

theorem radius_nonneg (N : ℕ) : 0≤radius N := Real.rpow_nonneg (Nat.cast_nonneg _) _

def UniformCubicUpper : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N → IsBh A 3 → (A.card:ℝ)^3≤(1+ε)*(N:ℝ)

theorem max_upper_of_uniform (hu : UniformCubicUpper) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, (Erdos241.f N 3:ℝ) ≤ (1+ε)*radius N := by
  filter_upwards [hu ε he] with N hN
  obtain ⟨A,hs,hb,hc⟩ := exists_maximizer N 3
  have h := hN A hs hb
  rw [hc,← f_eq_maxCard] at h
  have hpow : 1+ε ≤ (1+ε)^3 := by
    nlinarith [sq_nonneg ε,mul_nonneg he.le (sq_nonneg ε)]
  have hcube : (Erdos241.f N 3:ℝ)^3 ≤ ((1+ε)*radius N)^3 := by
    rw [mul_pow,radius_cube]
    exact h.trans (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg N))
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (mul_nonneg (by linarith) (radius_nonneg N))
    (by decide : (3:ℕ)≠0)).mp hcube

theorem root_of_uniform_upper (hl : type_of% @Erdos241.erdos_241.variants.lower_bound)
    (hu : UniformCubicUpper) : type_of% @Erdos241.erdos_241 := by
  obtain ⟨η,hη,hlow⟩ := hl
  change (fun N : ℕ => (Erdos241.f N 3:ℝ)-radius N) =o[atTop] radius
  apply Asymptotics.isLittleO_iff.mpr
  intro ε he
  filter_upwards [Asymptotics.isLittleO_iff.mp hη he,hlow,max_upper_of_uniform hu he]
    with N hsmall hlowN hupper
  change (1+η N)*radius N ≤ (Erdos241.f N 3:ℝ) at hlowN
  have hb : |η N|≤ε := by simpa [Real.norm_eq_abs] using hsmall
  have hneg := mul_le_mul_of_nonneg_right (abs_le.mp hb).1 (radius_nonneg N)
  change ‖(Erdos241.f N 3:ℝ)-radius N‖ ≤ ε*‖radius N‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (radius_nonneg N)]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem uniform_upper_of_root (hroot : type_of% @Erdos241.erdos_241) : UniformCubicUpper := by
  change (fun N : ℕ => (Erdos241.f N 3:ℝ)-radius N) =o[atTop] radius at hroot
  intro ε he
  let δ := min 1 (ε/7)
  have hd : 0<δ := lt_min (by norm_num) (by positivity)
  have hd1 : δ≤1 := min_le_left _ _
  have hde : δ≤ε/7 := min_le_right _ _
  have hd2 : δ^2≤δ := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1)]
  have hd3 : δ^3≤δ^2 := by nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hd1)]
  have hpow : (1+δ)^3≤1+ε := by nlinarith only [hd2,hd3,hde]
  filter_upwards [Asymptotics.isLittleO_iff.mp hroot hd] with N hN
  intro A hs hb
  have hc : (A.card:ℝ)≤(Erdos241.f N 3:ℝ) := by
    rw [f_eq_maxCard]
    exact_mod_cast card_le_maxCard hs hb
  change ‖(Erdos241.f N 3:ℝ)-radius N‖ ≤ δ*‖radius N‖ at hN
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (radius_nonneg N)] at hN
  have hA : (A.card:ℝ) ≤ (1+δ)*radius N := by linarith [(abs_le.mp hN).2]
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hA 3
  rw [mul_pow,radius_cube] at h
  exact h.trans (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg N))

theorem root_iff_uniform_upper (hl : type_of% @Erdos241.erdos_241.variants.lower_bound) :
    (type_of% @Erdos241.erdos_241) ↔ UniformCubicUpper :=
  ⟨uniform_upper_of_root,root_of_uniform_upper hl⟩

end W34IntervalRoot
