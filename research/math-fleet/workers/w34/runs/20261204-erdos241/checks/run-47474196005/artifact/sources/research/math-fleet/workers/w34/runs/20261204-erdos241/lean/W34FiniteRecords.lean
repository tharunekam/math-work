import W34VerifiedLowerBridge
import W34ExtremalRestriction

/-! # Finite density records and simultaneous bounds on all shorter progressions -/

open Filter Topology

namespace W34FiniteRecords

open W34B3 W34Maximum W34UpstreamBridge W34ExtremalRestriction W34IntervalRoot

noncomputable def score (K N : ℕ) : ℝ :=
  (Erdos241.f N 3:ℝ)^3 / ((N:ℝ)+(K:ℝ))

def IsRecord (K N : ℕ) : Prop := ∀ L ≤ N, score K L ≤ score K N

theorem record_in_prefix (K M : ℕ) :
    ∃ N ≤ M, IsRecord K N ∧ score K M ≤ score K N := by
  classical
  let J := Finset.range (M+1)
  have hM : M ∈ J := Finset.mem_range.mpr (Nat.lt_succ_self _)
  obtain ⟨N,hN,hh⟩ := Finset.exists_max_image J (score K) ⟨M,hM⟩
  have hn : N ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hN)
  refine ⟨N,hn,fun L hL => hh L (Finset.mem_range.mpr (by omega)),hh M hM⟩

theorem comparison {K N L : ℕ} (hK : 0<K) (hr : IsRecord K N) (hL : L≤N)
    {B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 L) (hb : IsBh B 3) :
    (B.card:ℝ)^3*((N:ℝ)+K) ≤ (Erdos241.f N 3:ℝ)^3*((L:ℝ)+K) := by
  have hc : B.card ≤ Erdos241.f L 3 := by rw [f_eq_maxCard]; exact card_le_maxCard hB hb
  have hKR : (0:ℝ)<(K:ℝ) := by exact_mod_cast hK
  have hpN : 0<(N:ℝ)+K := by positivity
  have hpL : 0<(L:ℝ)+K := by positivity
  have hle := (div_le_div_iff₀ hpL hpN).mp (hr L hL)
  have hcR : (B.card:ℝ)≤(Erdos241.f L 3:ℝ) := by exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcR 3) hpN.le).trans hle

theorem progression_comparison {K N L q d : ℕ} (hK : 0<K) (hr : IsRecord K N)
    (hL : L≤N) (hq : 0<q) {A : Finset ℕ} (hb : IsBh A 3) :
    ((progressionSlice A q d L).card:ℝ)^3*((N:ℝ)+K) ≤
      (Erdos241.f N 3:ℝ)^3*((L:ℝ)+K) :=
  comparison hK hr hL (Finset.filter_subset _ _) (slice_B3 hb hq d L)

def RecordUpper : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ K : ℕ, 0<K ∧ ∀ N, IsRecord K N → score K N ≤ 1+ε

theorem recordUpper_of_uniform (hh : UniformCubicUpper) : RecordUpper := by
  intro ε he
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp (hh ε he)
  let K := T^3+1
  have hk : 0<K := by dsimp [K]; omega
  have hk' : (0:ℝ)<(K:ℝ) := by exact_mod_cast hk
  refine ⟨K,hk,?_⟩
  intro N _
  unfold score
  apply (div_le_iff₀ (show (0:ℝ)<(N:ℝ)+K by positivity)).mpr
  by_cases htn : T≤N
  · obtain ⟨A,hs,hb,hcard⟩ := exists_maximizer N 3
    have h := hT N htn A hs hb
    rw [hcard,← f_eq_maxCard] at h
    linarith only [h,mul_nonneg (show 0≤1+ε by linarith) hk'.le]
  · have hc : Erdos241.f N 3 ≤ T := by
      rw [f_eq_maxCard]
      exact (maxCard_le N 3).trans (by omega)
    have hle : (Erdos241.f N 3)^3 ≤ K := (Nat.pow_le_pow_left hc 3).trans (by dsimp [K]; omega)
    have hle' : (Erdos241.f N 3:ℝ)^3 ≤ (K:ℝ) := by exact_mod_cast hle
    have hN : (0:ℝ)≤(N:ℝ) := Nat.cast_nonneg _
    nlinarith only [hle',hN,mul_nonneg he.le (add_nonneg hN hk'.le)]

theorem uniform_of_recordUpper (hh : RecordUpper) : UniformCubicUpper := by
  intro ε he
  obtain ⟨K,hK,h⟩ := hh (ε/2) (by positivity)
  have he' : 0<ε/2 := by positivity
  obtain ⟨T,hT⟩ := exists_nat_gt ((1+ε/2)*(K:ℝ)/(ε/2))
  filter_upwards [Filter.eventually_ge_atTop T] with N hN
  intro A hs hb
  have hTN : (T:ℝ)≤(N:ℝ) := by exact_mod_cast hN
  have hlarge := (div_lt_iff₀ he').mp (hT.trans_le hTN)
  obtain ⟨P,_,hr,hscore⟩ := record_in_prefix K N
  have hp : (0:ℝ)<(K:ℝ) := by exact_mod_cast hK
  have hsco := (div_le_iff₀ (show (0:ℝ)<(N:ℝ)+K by positivity)).mp (hscore.trans (h P hr))
  have hc : A.card ≤ Erdos241.f N 3 := by rw [f_eq_maxCard]; exact card_le_maxCard hs hb
  have hc' : (A.card:ℝ)≤(Erdos241.f N 3:ℝ) := by exact_mod_cast hc
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hc' 3
  linarith only [hsco,hlarge,hpow]

theorem root_iff_recordUpper : (type_of% @Erdos241.erdos_241) ↔ RecordUpper := by
  rw [W34VerifiedLowerBridge.root_iff_cubic_upper]
  exact ⟨recordUpper_of_uniform,uniform_of_recordUpper⟩

end W34FiniteRecords
