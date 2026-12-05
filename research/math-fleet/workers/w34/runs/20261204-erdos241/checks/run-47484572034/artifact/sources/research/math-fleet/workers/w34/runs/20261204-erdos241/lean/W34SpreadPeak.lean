import W34FourierPeakInverse
import W34SpreadReduction

/-! # Large Fourier peaks on the residue-spread class needed for the root -/

namespace W34SpreadPeak

open W34B3 W34FourierPeak W34FourierPeakInverse W34SpreadReduction

theorem near_integer_of_spread {A : Finset ℕ} {N : ℕ} (hb : IsBh A 3)
    (hs : A ⊆ Finset.Icc 1 N) (hspread : Spread A) (hm : 3 ≤ A.card)
    {θ δ : ℝ} (hd : 0 < δ) (hpeak : (1-δ^2)*(A.card:ℝ) ≤ ‖fourierSum A θ‖)
    (hscale : 432*(N:ℝ)*δ < (7*(A.card:ℝ)/8)^3) :
    ∃ b : ℤ, ((7*(A.card:ℝ)/8)^3/4-1)*|θ-b| ≤ 6*δ := by
  obtain ⟨D,q,b,hsub,hmass,hq,_,hcon,_,herr⟩ := peak_residue hb hs hm hd hpeak hscale
  have hqu : q = 1 := by
    by_contra hn
    have hq' : 2 ≤ q.toNat := by omega
    have he : (q.toNat:ℤ)=q := Int.toNat_of_nonneg hq.le
    have hcon' : ∀ s ∈ D, ∀ t ∈ D, (q.toNat:ℤ) ∣ (t:ℤ)-s := by simpa only [he] using hcon
    have hbad := hspread q.toNat hq' D hsub hcon'
    have hbad' : 5*(D.card:ℝ) ≤ 4*(A.card:ℝ) := by exact_mod_cast hbad
    have hm' : (3:ℝ) ≤ (A.card:ℝ) := by exact_mod_cast hm
    linarith only [hm',hbad',hmass]
  exact ⟨b,by simpa only [hqu,Int.cast_one,one_mul] using herr⟩

theorem peak_gap_of_spread {A : Finset ℕ} {N : ℕ} (hb : IsBh A 3)
    (hs : A ⊆ Finset.Icc 1 N) (hspread : Spread A) (hm : 3 ≤ A.card)
    {θ δ : ℝ} (hd : 0 < δ) (hscale : 432*(N:ℝ)*δ < (7*(A.card:ℝ)/8)^3)
    (hfar : ∀ b : ℤ, 6*δ < ((7*(A.card:ℝ)/8)^3/4-1)*|θ-b|) :
    ‖fourierSum A θ‖ < (1-δ^2)*(A.card:ℝ) := by
  by_contra! hp
  obtain ⟨b,hb'⟩ := near_integer_of_spread hb hs hspread hm hd hp hscale
  exact (not_lt_of_ge hb') (hfar b)

end W34SpreadPeak
