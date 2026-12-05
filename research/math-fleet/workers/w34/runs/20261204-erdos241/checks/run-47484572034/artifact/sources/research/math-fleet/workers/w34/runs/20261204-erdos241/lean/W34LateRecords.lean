import W34FiniteRecords
import W34SeparatedRoot

/-! # Prefix records at scales large compared with the regularizing length

Every maximizer at a record with N ≥ 200K is spread. A counterexample to
the upstream limit must persist among such maximizers, which also satisfy
the progression comparison at every shorter scale and the Fourier gap.
-/

open Filter Topology

namespace W34LateRecords

open W34B3 W34Maximum W34UpstreamBridge W34ExtremalRestriction W34RootLimsup W34FiniteRecords
open W34IntervalRoot W34SpreadReduction W34SeparatedRoot

theorem spread_of_late_record {K N : ℕ} (hk : 0<K) (hl : 200*K≤N) (hr : IsRecord K N)
    {A : Finset ℕ} (hs : A ⊆ Finset.Icc 1 N) (hb : IsBh A 3)
    (ha : A.card = Erdos241.f N 3) : Spread A := by
  rcases half_interval_dichotomy hs hb with h | h
  · exact h
  exfalso
  let L := N/2+1
  have hLN : L≤N := by dsimp [L]; omega
  have hK : (0:ℝ)<(K:ℝ) := by exact_mod_cast hk
  have hLp : 0<(L:ℝ)+K := by positivity
  have hNp : 0<(N:ℝ)+K := by positivity
  have hrec := (div_le_div_iff₀ hLp hNp).mp (hr L hLN)
  rw [← ha] at hrec
  have hstrict : 4*(A.card:ℝ)<5*(Erdos241.f L 3:ℝ) := by exact_mod_cast h
  have hcube : (4*(A.card:ℝ))^3<(5*(Erdos241.f L 3:ℝ))^3 := by gcongr
  have hn : 125*(L+K)≤64*(N+K) := by dsimp [L]; omega
  have hn' : 125*((L:ℝ)+K)≤64*((N:ℝ)+K) := by exact_mod_cast hn
  have ht := mul_le_mul_of_nonneg_left hn' (show 0≤(A.card:ℝ)^3 by positivity)
  have hu := mul_lt_mul_of_pos_right hcube hNp
  nlinarith only [ht,hu,hrec]

def LateUpper : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ T : ℕ, ∃ K : ℕ, T≤K ∧ 0<K ∧ ∀ N, IsRecord K N →
    200*K≤N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → IsBh A 3 →
      A.card = Erdos241.f N 3 → N≤A.card^3 → Spread A → Separated A N →
      score K N ≤ 1+ε

theorem lateUpper_of_uniform (hu : UniformCubicUpper) : LateUpper := by
  intro ε he T
  obtain ⟨S,hS⟩ := Filter.eventually_atTop.mp (hu ε he)
  let K := max T S + 1
  have hST : S≤K := (le_max_right T S).trans (Nat.le_succ _)
  refine ⟨K,(le_max_left T S).trans (Nat.le_succ _),Nat.succ_pos _,?_⟩
  intro N _ hN A hs hb ha _ _ _
  have h := hS N (by omega) A hs hb
  have hK : (0:ℝ)<(K:ℝ) := by exact_mod_cast (show 0<K by dsimp [K]; omega)
  unfold score
  apply (div_le_iff₀ (show 0<(N:ℝ)+K by positivity)).mpr
  rw [← ha]
  linarith only [h,mul_nonneg (show 0≤1+ε by linarith) hK.le]

theorem limsup_le_one_of_late (hh : LateUpper) : upperLimit≤1 := by
  by_contra! hbig
  have hpos : 0<upperLimit := lt_trans zero_lt_one hbig
  let y : ℝ := max ((1+upperLimit)/2) ((999/1000:ℝ)*upperLimit)
  have hy : y<upperLimit := max_lt (by linarith only [hbig]) (by linarith only [hpos])
  have h1y : (1:ℝ)≤y := (show 1≤(1+upperLimit)/2 by linarith only [hbig]).trans (le_max_left _ _)
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp
    (eventual_maximumDensity (show 0<upperLimit/1000 by positivity))
  let S := max 27 T
  obtain ⟨K,hSK,hK,h⟩ := hh ((upperLimit-1)/2) (by linarith only [hbig]) (S^3+1)
  have hKr : (0:ℝ)<(K:ℝ) := by exact_mod_cast hK
  have hbound : ∀ N, score K N≤y := by
    intro M
    obtain ⟨N,_,hr,hmn⟩ := record_in_prefix K M
    apply hmn.trans
    obtain ⟨A,hs,hb,hc⟩ := exists_maximizer N 3
    have ha : A.card = Erdos241.f N 3 := by simpa only [f_eq_maxCard] using hc
    have hp : 0<(N:ℝ)+K := by positivity
    by_cases hsmall : N<S
    · have hf : Erdos241.f N 3≤S := by
        rw [f_eq_maxCard]
        exact (maxCard_le N 3).trans hsmall.le
      have hk' : (Erdos241.f N 3)^3≤K := (Nat.pow_le_pow_left hf 3).trans (by omega)
      have hk'' : (Erdos241.f N 3:ℝ)^3≤(K:ℝ) := by exact_mod_cast hk'
      apply le_trans _ h1y
      exact (div_le_iff₀ hp).mpr (by linarith only [hk'',(show 0≤(N:ℝ) from Nat.cast_nonneg _)])
    have hTN : T≤N := (le_max_right 27 T).trans (Nat.le_of_not_gt hsmall)
    have hn : 27≤N := (le_max_left 27 T).trans (Nat.le_of_not_gt hsmall)
    by_cases hlate : 200*K≤N
    · by_cases hd : N≤A.card^3
      · have hm : 3≤A.card := by
          by_contra! ht
          have hh' := Nat.pow_le_pow_left (show A.card≤2 by omega) 3
          omega
        have hsp := spread_of_late_record hK hlate hr hs hb ha
        have hh' := h N hr hlate A hs hb ha hd hsp (separated_of_spread hb hs hsp hm hd)
        exact hh'.trans ((show 1+(upperLimit-1)/2 ≤ (1+upperLimit)/2 by linarith).trans
          (le_max_left _ _))
      · have hf : (A.card:ℝ)^3≤(N:ℝ) := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hd))
        apply le_trans _ h1y
        apply (div_le_iff₀ hp).mpr
        rw [← ha]
        linarith only [hf,hKr]
    · have hnpos : (0:ℝ)<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
      have hnear := hT N hTN
      change (Erdos241.f N 3:ℝ)^3/(N:ℝ)<upperLimit+upperLimit/1000 at hnear
      have hf := (div_lt_iff₀ hnpos).mp hnear
      have hNK : (N:ℝ)≤200*(K:ℝ) := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hlate))
      have hmul := mul_le_mul_of_nonneg_left hNK hpos.le
      apply le_trans _ (le_max_right _ _)
      exact (div_le_iff₀ hp).mpr (by nlinarith only [hf,hmul,mul_nonneg hpos.le hKr.le])
  have hgap : 0<(upperLimit-y)/2 := by linarith only [hy]
  obtain ⟨J,hJ⟩ := exists_nat_gt (y*(K:ℝ)/((upperLimit-y)/2))
  have hev : ∀ᶠ N : ℕ in atTop, maximumDensity N≤(upperLimit+y)/2 := by
    filter_upwards [Filter.eventually_ge_atTop (max 1 J)] with N hN
    have hNp : (0:ℝ)<(N:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0<1)
      ((le_max_left 1 J).trans hN))
    have hJN : (J:ℝ)≤(N:ℝ) := by exact_mod_cast ((le_max_right 1 J).trans hN)
    have hcut := (div_lt_iff₀ hgap).mp (hJ.trans_le hJN)
    have hs := (div_le_iff₀ (show 0<(N:ℝ)+K by positivity)).mp (hbound N)
    exact (div_le_iff₀ hNp).mpr (by linarith only [hcut,hs])
  have hlim := Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_eventually_le _ (Filter.Eventually.of_forall maximumDensity_nonneg)) hev
  change upperLimit≤(upperLimit+y)/2 at hlim
  linarith only [hlim,hy]

theorem root_iff_lateUpper : (type_of% @Erdos241.erdos_241) ↔ LateUpper := by
  rw [W34VerifiedLowerBridge.root_iff_cubic_upper]
  exact ⟨lateUpper_of_uniform,fun h => cubic_upper_of_limsup (limsup_le_one_of_late h)⟩

end W34LateRecords
