import W34FourierPeak
import W34B3ArcInverse

/-! # A large Fourier peak of an interval B3 set forces a rational approximation -/

namespace W34FourierPeakInverse

open W34Signed W34FourierPeak W34B3ArcInverse

theorem peak_residue {A : Finset ℕ} {N : ℕ} (hb : IsB3 A)
    (hN : A ⊆ Finset.Icc 1 N) (hm : 3 ≤ A.card) {θ δ : ℝ} (hd : 0 < δ)
    (hpeak : (1-δ^2)*(A.card:ℝ) ≤ ‖fourierSum A θ‖)
    (hscale : 432*(N:ℝ)*δ < (7*(A.card:ℝ)/8)^3) :
    ∃ (D : Finset ℕ) (q b : ℤ), D ⊆ A ∧ 7*(A.card:ℝ)/8 ≤ (D.card:ℝ) ∧
      0 < q ∧ IsCoprime q b ∧ (∀ s ∈ D, ∀ t ∈ D, q ∣ (t:ℤ)-s) ∧
      (q:ℝ)*((7*(A.card:ℝ)/8)^3/4-1) ≤ 3*(N:ℝ) ∧
      ((7*(A.card:ℝ)/8)^3/4-1)*|(q:ℝ)*θ-b| ≤ 6*δ := by
  obtain ⟨β,D,hsub,hD,hloss⟩ := captured_arc A θ δ hd.le
  have hp : 0 < δ^2 := sq_pos_of_pos hd
  have hmass : 7*(A.card:ℝ)/8 ≤ (D.card:ℝ) := by
    by_contra! h
    have hx := mul_pos (sub_pos.mpr h) hp
    nlinarith only [hx,hloss,hpeak]
  have hm' : (3:ℝ) ≤ (A.card:ℝ) := by exact_mod_cast hm
  have hk' : (2:ℝ) ≤ (D.card:ℝ) := by linarith
  have hk : 2 ≤ D.card := by exact_mod_cast hk'
  have hbD : IsB3 D := fun u v hu hv h₁ h₂ =>
    hb u v hu hv (fun x hx => hsub (h₁ x hx)) (fun x hx => hsub (h₂ x hx))
  have hcube : (7*(A.card:ℝ)/8)^3 ≤ (D.card:ℝ)^3 :=
    pow_le_pow_left₀ (by positivity) hmass 3
  obtain ⟨q,b,hq,hcop,hcon,hbound,herr⟩ :=
    occupied_arc_inverse hbD (hsub.trans hN) hk hd.le hD (hscale.trans_le hcube)
  have hq' : (0:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq.le
  have hw : (7*(A.card:ℝ)/8)^3/4-1 ≤ (D.card:ℝ)^3/4-1 := by linarith only [hcube]
  exact ⟨D,q,b,hsub,hmass,hq,hcop,hcon,(mul_le_mul_of_nonneg_left hw hq').trans hbound,
    (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans herr⟩

end W34FourierPeakInverse
