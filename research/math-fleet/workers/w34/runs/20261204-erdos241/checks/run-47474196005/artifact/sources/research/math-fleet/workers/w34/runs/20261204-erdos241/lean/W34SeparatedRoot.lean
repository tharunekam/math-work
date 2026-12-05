import W34SpreadPeak

/-! # An explicit Fourier-separated subclass sufficient for the exact upstream conjecture -/

open Filter Topology

namespace W34SeparatedRoot

open W34B3 W34FourierPeak W34SpreadReduction W34SpreadPeak

def Separated (A : Finset ℕ) (N : ℕ) : Prop :=
  ∀ θ : ℝ, (∀ b : ℤ, 1/12 ≤ (N:ℝ)*|θ-b|) →
    ‖fourierSum A θ‖ < (1-(1/648:ℝ)^2)*(A.card:ℝ)

theorem separated_of_spread {A : Finset ℕ} {N : ℕ} (hb : IsBh A 3)
    (hs : A ⊆ Finset.Icc 1 N) (hh : Spread A) (hm : 3≤A.card) (hd : N≤A.card^3) :
    Separated A N := by
  have hNr : (N:ℝ)≤(A.card:ℝ)^3 := by exact_mod_cast hd
  have hmin : 27≤(A.card:ℝ)^3 := by
    have h := Nat.pow_le_pow_left hm 3
    exact_mod_cast h
  have hscale : 432*(N:ℝ)*(1/648:ℝ)<(7*(A.card:ℝ)/8)^3 := by
    nlinarith only [hNr,hmin]
  have hcoef : (N:ℝ)/8≤(7*(A.card:ℝ)/8)^3/4-1 := by
    nlinarith only [hNr,hmin]
  intro θ hθ
  apply peak_gap_of_spread hb hs hh hm (by norm_num : (0:ℝ)<1/648) hscale
  intro b
  have h := mul_le_mul_of_nonneg_right hcoef (abs_nonneg (θ-b))
  linarith only [h,hθ b]

def SeparatedUpper : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    IsBh A 3 → Separated A N → (A.card:ℝ)^3≤(1+ε)*(N:ℝ)

theorem root_iff_separatedUpper : (type_of% @Erdos241.erdos_241) ↔ SeparatedUpper := by
  constructor
  · intro hr ε he
    have hh := W34VerifiedLowerBridge.root_iff_cubic_upper.mp hr ε he
    filter_upwards [hh] with N hn
    exact fun A hs hb _ => hn A hs hb
  · intro hf
    apply root_iff_spreadUpper.mpr
    intro ε he
    filter_upwards [hf ε he,Filter.eventually_ge_atTop 27] with N hN hn
    intro A hs hb hh
    have hpos := mul_nonneg he.le (Nat.cast_nonneg N : (0:ℝ)≤N)
    by_cases hd : N≤A.card^3
    · have hm : 3≤A.card := by
        by_contra! ht
        have h := Nat.pow_le_pow_left (show A.card≤2 by omega) 3
        omega
      exact hN A hs hb (separated_of_spread hb hs hh hm hd)
    · have hsmall : (A.card:ℝ)^3≤(N:ℝ) := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hd))
      linarith only [hsmall,hpos]

end W34SeparatedRoot
