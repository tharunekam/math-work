import W34DensityLimit

/-! # Interval and progression restrictions along globally extremizing B3 sequences -/

open Filter Topology

namespace W34ExtremalRestriction

open W34B3 W34Maximum W34UpstreamBridge W34DensityLimit

def progressionSlice (A : Finset ℕ) (q d L : ℕ) : Finset ℕ :=
  (Finset.Icc 1 L).filter (fun j => q*j+d ∈ A)

theorem slice_B3 {A : Finset ℕ} (hb : IsBh A 3) {q : ℕ} (hq : 0 < q) (d L : ℕ) :
    IsBh (progressionSlice A q d L) 3 := by
  apply (isBh_affine_iff _ 3 q d hq).mp
  apply isBh_mono_set hb
  intro a ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
  exact (Finset.mem_filter.mp hj).2

theorem slice_card_le {A : Finset ℕ} (hb : IsBh A 3) {q : ℕ} (hq : 0 < q) (d L : ℕ) :
    (progressionSlice A q d L).card ≤ Erdos241.f L 3 := by
  rw [f_eq_maxCard]
  exact card_le_maxCard (Finset.filter_subset _ _) (slice_B3 hb hq d L)

noncomputable def maximumDensity (N : ℕ) : ℝ := (Erdos241.f N 3 : ℝ)^3 / N

noncomputable def upperLimit : ℝ := limsup maximumDensity atTop

theorem maximumDensity_bounded : atTop.IsBoundedUnder (· ≤ ·) maximumDensity := by
  refine ⟨12,?_⟩
  change ∀ᶠ N : ℕ in atTop, maximumDensity N ≤ 12
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  obtain ⟨A,hs,hb,hc⟩ := exists_maximizer N 3
  have h := density_le_twelve (show 0 < N by omega) hs hb
  simpa only [density,maximumDensity,f_eq_maxCard,hc] using h

theorem eventual_maximumDensity {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, maximumDensity N < upperLimit+ε :=
  Filter.eventually_lt_add_pos_of_limsup_le maximumDensity_bounded le_rfl he

theorem local_density_le {A : Finset ℕ} (hb : IsBh A 3) {q : ℕ} (hq : 0 < q) (d L : ℕ) :
    density (progressionSlice A q d L) L ≤ maximumDensity L := by
  have hh : ((progressionSlice A q d L).card:ℝ) ≤ (Erdos241.f L 3:ℝ) := by
    exact_mod_cast slice_card_le hb hq d L
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 3) (Nat.cast_nonneg _)

theorem mass_times_density_le {N L q d : ℕ → ℕ} {A : ℕ → Finset ℕ} {p z ℓ : ℝ}
    (hb : ∀ i, IsBh (A i) 3) (hq : ∀ i, 0 < q i) (hn : ∀ i, 0 < N i)
    (hm : ∀ i, 0 < (A i).card) (hl : 0 < ℓ) (hL : Tendsto L atTop atTop)
    (hspan : Tendsto (fun i => (L i:ℝ)/(N i:ℝ)) atTop (𝓝 ℓ))
    (hd : Tendsto (fun i => density (A i) (N i)) atTop (𝓝 z))
    (hp : Tendsto (fun i => ((progressionSlice (A i) (q i) (d i) (L i)).card:ℝ)/(A i).card)
      atTop (𝓝 p)) : p^3*z ≤ upperLimit*ℓ := by
  have hbound (ε : ℝ) (he : 0 < ε) : p^3*z ≤ (upperLimit+ε)*ℓ := by
    apply le_of_tendsto_of_tendsto ((hp.pow 3).mul hd) (tendsto_const_nhds.mul hspan)
    filter_upwards [hL.eventually (eventual_maximumDensity he),
      hL.eventually (Filter.eventually_ge_atTop 1)] with i hi hLi
    let S := progressionSlice (A i) (q i) (d i) (L i)
    have hmass : density S (L i) ≤ upperLimit+ε :=
      (local_density_le (hb i) (hq i) (d i) (L i)).trans hi.le
    have hLp : (0:ℝ) < (L i:ℝ) := by exact_mod_cast (show 0 < L i by omega)
    have hNp : (0:ℝ) < (N i:ℝ) := by exact_mod_cast hn i
    have hmp : (0:ℝ) < ((A i).card:ℝ) := by exact_mod_cast hm i
    have hcard := (div_le_iff₀ hLp).mp hmass
    change ((S.card:ℝ)/(A i).card)^3 * density (A i) (N i) ≤ (upperLimit+ε)*((L i:ℝ)/(N i:ℝ))
    calc
      _ = (S.card:ℝ)^3 / (N i:ℝ) := by
        dsimp [density]
        field_simp [ne_of_gt hmp,ne_of_gt hNp]
      _ ≤ ((upperLimit+ε)*(L i:ℝ))/(N i:ℝ) := div_le_div_of_nonneg_right hcard hNp.le
      _ = _ := mul_div_assoc _ _ _
  by_contra! hbad
  let ε := (p^3*z-upperLimit*ℓ)/(2*ℓ)
  have he : 0 < ε := div_pos (sub_pos.mpr hbad) (by positivity)
  have hmul : ε*(2*ℓ) = p^3*z-upperLimit*ℓ := div_mul_cancel₀ _ (by positivity)
  nlinarith only [hbound ε he,hmul,hbad]

theorem extremal_mass_le {p ℓ : ℝ} (h : p^3*upperLimit ≤ upperLimit*ℓ)
    (hpos : 0 < upperLimit) : p^3 ≤ ℓ := by
  by_contra! hbad
  nlinarith only [h,mul_pos (sub_pos.mpr hbad) hpos]

end W34ExtremalRestriction
