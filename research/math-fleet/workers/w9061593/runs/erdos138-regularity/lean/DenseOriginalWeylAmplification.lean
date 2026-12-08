import AmplifyOriginalWeylHits

namespace E138Regularity.Higher
open Finset

/-- A δ-dense set of true incomplete return times forces a bounded
short denominator with one extra full power of the ambient interval
in the error. The grid widths are rounded here, independently of the
choice of the original good shifts. -/
theorem dense_original_weyl_amplification (S : Finset ℕ) (N : ℕ) (β ε δ : ℝ)
    (bounded : ∀ x ∈ S, x<N) (dp : 0<δ) (du : δ≤1) (ep : 0≤ε)
    (density : δ*(N:ℝ)≤S.card) (size : 20≤δ^2*(N:ℝ))
    (noWrap : (N:ℝ)*(2*ε)<1/2)
    (hits : ∀ h ∈ S, ∃ m : ℤ, |(h:ℝ)*β-(m:ℝ)|≤ε) :
    ∃ t : ℕ, ∃ z : ℤ, 0<t ∧ (t:ℝ)*δ≤5 ∧
      (δ^2*(N:ℝ))*|(t:ℝ)*β-(z:ℝ)|≤40*ε := by
  classical
  let B := ⌈4/δ⌉₊
  have lb : 4/δ≤(B:ℝ) := Nat.le_ceil _
  have ub : (B:ℝ)<4/δ+1 := Nat.ceil_lt_add_one (by positivity)
  have bp : 0<B := Nat.ceil_pos.mpr (by positivity)
  have bpos : 0<(B:ℝ) := by exact_mod_cast bp
  have b1 : 1≤(B:ℝ) := by exact_mod_cast bp
  have low : 4≤(B:ℝ)*δ := (div_le_iff₀ dp).mp lb
  have high : (B:ℝ)*δ≤5 := by
    have h := mul_lt_mul_of_pos_right ub dp
    rw [add_mul,div_mul_cancel₀ _ dp.ne',one_mul] at h
    linarith only [h,du]
  have room : 4*(B:ℝ)≤δ*N := by
    by_contra! wrong
    have strict := mul_lt_mul_of_pos_right wrong dp
    nlinarith only [strict,high,size]
  have dy : 0<δ*(N:ℝ) := lt_of_lt_of_le (by positivity : 0<4*(B:ℝ)) room
  let W := δ*(N:ℝ)/(2*(B:ℝ))
  have wlarge : 2≤W := (le_div_iff₀ (by positivity)).mpr (by linarith only [room])
  let K := ⌊W⌋₊
  have kp : 0<K := Nat.floor_pos.mpr (by linarith only [wlarge])
  have klow : W/2≤(K:ℝ) := by linarith only [Nat.lt_floor_add_one W,wlarge]
  have khigh : (K:ℝ)≤W := Nat.floor_le (by linarith only [wlarge])
  have rk : 4*(B:ℝ)*K≥δ*N := by
    have h := (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp klow
    change δ*(N:ℝ)/(2*(B:ℝ))≤(K:ℝ)*2 at h
    have cap := (div_le_iff₀ (by positivity : 0<2*(B:ℝ))).mp h
    nlinarith only [cap]
  have coarse : N/B+1<S.card := by
    have f : ((N/B:ℕ):ℝ)*(B:ℝ)≤N := by exact_mod_cast Nat.div_mul_le_self N B
    have paid := mul_le_mul_of_nonneg_right low (by positivity : 0≤((N/B:ℕ):ℝ))
    have used := mul_le_mul_of_nonneg_right f dp.le
    have le : 4*((N/B:ℕ):ℝ)≤δ*N := by nlinarith only [paid,used]
    have real : ((N/B:ℕ):ℝ)+1<S.card := by linarith only [le,room,b1,density]
    exact_mod_cast real
  have many : B*K<S.card := by
    have h := (le_div_iff₀ (by positivity : 0<2*(B:ℝ))).mp khigh
    have real : (B:ℝ)*K<S.card := by nlinarith only [h,dy,density]
    exact_mod_cast real
  obtain ⟨t,z,tp,ts,err⟩ :=
    amplify_original_weyl_hits S N B K β ε bounded bp kp coarse many ep noWrap hits
  have kreal : 0<(K:ℝ) := by exact_mod_cast kp
  have gain := (le_div_iff₀ kreal).mp err
  let e := |(t:ℝ)*β-(z:ℝ)|
  have coeff : δ^2*(N:ℝ)≤20*(K:ℝ) := calc
    _ = δ*(δ*N) := by ring
    _ ≤ δ*(4*(B:ℝ)*K) := mul_le_mul_of_nonneg_left rk dp.le
    _ = (4*((B:ℝ)*δ))*(K:ℝ) := by ring
    _ ≤ 20*(K:ℝ) := mul_le_mul_of_nonneg_right (by linarith only [high]) kreal.le
  refine ⟨t,z,tp,(mul_le_mul_of_nonneg_right (by exact_mod_cast ts) dp.le).trans high,?_⟩
  calc
    _ ≤ (20*(K:ℝ))*e := mul_le_mul_of_nonneg_right coeff (abs_nonneg _)
    _ = 20*(e*(K:ℝ)) := by ring
    _ ≤ 20*(2*ε) := mul_le_mul_of_nonneg_left gain (by norm_num)
    _ = 40*ε := by ring

end E138Regularity.Higher
