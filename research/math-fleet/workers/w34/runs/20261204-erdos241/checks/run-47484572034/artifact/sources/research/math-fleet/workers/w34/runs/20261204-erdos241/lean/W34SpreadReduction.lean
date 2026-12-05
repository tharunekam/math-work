import W34ResidueCompression
import W34RootLimsup

/-! # It suffices to bound sets with at most four fifths in every proper residue class -/

open Filter Topology

namespace W34SpreadReduction

open W34B3 W34Maximum W34UpstreamBridge W34ExtremalRestriction W34RootLimsup
open W34IntervalRoot W34ResidueCompression

def Spread (A : Finset ℕ) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ D : Finset ℕ, D ⊆ A →
    (∀ s ∈ D, ∀ t ∈ D, (q:ℤ) ∣ (t:ℤ)-s) → 5*D.card ≤ 4*A.card

def SpreadUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    IsBh A 3 → Spread A → (A.card:ℝ)^3 ≤ (1+ε)*(N:ℝ)

theorem half_interval_dichotomy {A : Finset ℕ} {N : ℕ}
    (hs : A ⊆ Finset.Icc 1 N) (hb : IsBh A 3) :
    Spread A ∨ 4*A.card < 5*Erdos241.f (N/2+1) 3 := by
  classical
  by_cases hh : Spread A
  · exact Or.inl hh
  right
  unfold Spread at hh
  push Not at hh
  obtain ⟨q,hq,D,hsub,hcon,hbig⟩ := hh
  have h := card_le_short_f (isBh_mono_set hb hsub) (hsub.trans hs) (by omega : 0<q) hcon
  have hle : Erdos241.f (N/q+1) 3 ≤ Erdos241.f (N/2+1) 3 := by
    rw [f_eq_maxCard,f_eq_maxCard]
    exact maxCard_mono_left (Nat.add_le_add_right (Nat.div_le_div_left hq (by decide)) 1)
  omega

theorem spreadUpper_of_uniform (h : UniformCubicUpper) : SpreadUpper := by
  intro ε he
  filter_upwards [h ε he] with N hn
  intro A hs hb _
  exact hn A hs hb

theorem limsup_le_one_of_spread (h : SpreadUpper) : upperLimit ≤ 1 := by
  by_contra! hbig
  let y := max ((1+upperLimit)/2) ((99/100:ℝ)*upperLimit)
  have hp : 0 < upperLimit := lt_trans zero_lt_one hbig
  have hy : y < upperLimit := max_lt (by linarith only [hbig]) (by linarith only [hp])
  have hh := eventual_maximumDensity (show 0 < upperLimit/100 by positivity)
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp hh
  have hbound : ∀ᶠ N : ℕ in atTop, maximumDensity N ≤ y := by
    filter_upwards [h ((upperLimit-1)/2) (by linarith only [hbig]),
      Filter.eventually_ge_atTop (max 1000 (2*K))] with N hn hN
    have hNbig : 1000 ≤ N := (le_max_left _ _).trans hN
    have hnpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
    let L := N/2+1
    have hKL : K ≤ L := by have := (le_max_right 1000 (2*K)).trans hN; dsimp [L]; omega
    have hLpos : (0:ℝ) < (L:ℝ) := by exact_mod_cast (show 0<L by dsimp [L]; omega)
    obtain ⟨A,hs,hb,hcard⟩ := exists_maximizer N 3
    have hA : A.card = Erdos241.f N 3 := by simpa only [f_eq_maxCard] using hcard
    change (Erdos241.f N 3:ℝ)^3/(N:ℝ) ≤ y
    rw [← hA]
    apply (div_le_iff₀ hnpos).mpr
    rcases half_interval_dichotomy hs hb with hspread | hshort
    · have hc := hn A hs hb hspread
      have hys : (1+upperLimit)/2 ≤ y := le_max_left _ _
      calc
        (A.card:ℝ)^3 ≤ ((1+upperLimit)/2)*(N:ℝ) := by linarith only [hc]
        _ ≤ _ := mul_le_mul_of_nonneg_right hys hnpos.le
    · have hshort' : 4*(A.card:ℝ) ≤ 5*(Erdos241.f L 3:ℝ) := by exact_mod_cast hshort.le
      have hc := pow_le_pow_left₀ (by positivity) hshort' 3
      have hhalf := hK L hKL
      change (Erdos241.f L 3:ℝ)^3/(L:ℝ) < upperLimit+upperLimit/100 at hhalf
      have hf := (div_lt_iff₀ hLpos).mp hhalf
      have hnat : 1000*L ≤ 501*N := by dsimp [L]; omega
      have hreal : 1000*(L:ℝ) ≤ 501*(N:ℝ) := by exact_mod_cast hnat
      have hmul := mul_le_mul_of_nonneg_left hreal hp.le
      have hcoef : (A.card:ℝ)^3 ≤ ((99/100:ℝ)*upperLimit)*(N:ℝ) := by
        nlinarith only [hc,hf,hmul,mul_nonneg hp.le hnpos.le]
      exact hcoef.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnpos.le)
  have hl : upperLimit ≤ y := Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_eventually_le _ (Filter.Eventually.of_forall maximumDensity_nonneg))
    hbound
  exact (not_lt_of_ge hl) hy

theorem root_iff_spreadUpper : (type_of% @Erdos241.erdos_241) ↔ SpreadUpper := by
  rw [W34VerifiedLowerBridge.root_iff_cubic_upper]
  exact ⟨spreadUpper_of_uniform,fun h => cubic_upper_of_limsup (limsup_le_one_of_spread h)⟩

end W34SpreadReduction
