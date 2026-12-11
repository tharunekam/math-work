import Mathlib

/-! Short progression collision bounds for odd polarity matching repair.
The finite-field embedding and graph assembly remain in the written proof. -/
namespace Erdos552.ShortProgressionOrbit

theorem norm_bounds (a b L : ℤ) (ha : a ≠ 0)
    (ha₁ : -L ≤ a) (ha₂ : a ≤ L) (hb₁ : -L ≤ b) (hb₂ : b ≤ L) :
    0 < a^2 + a*b + b^2 ∧ a^2 + a*b + b^2 ≤ 3*L^2 := by
  have hapos : 0 < a^2 := by positivity
  have haSq : a^2 ≤ L^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha₂) (show 0 ≤ L+a by linarith)]
  have hbSq : b^2 ≤ L^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb₂) (show 0 ≤ L+b by linarith)]
  constructor
  · nlinarith only [hapos, sq_nonneg b, sq_nonneg (a+b)]
  · nlinarith only [haSq, hbSq, sq_nonneg (a-b)]

theorem no_norm_collision (a b L p : ℤ) (ha : a ≠ 0)
    (ha₁ : -L ≤ a) (ha₂ : a ≤ L) (hb₁ : -L ≤ b) (hb₂ : b ≤ L)
    (hp : 0 < p) (hsmall : 3*L^2 < p) :
    ¬ p ∣ a^2 + a*b + b^2 := by
  intro hd
  obtain ⟨t, ht⟩ := hd
  obtain ⟨hpos, hle⟩ := norm_bounds a b L ha ha₁ ha₂ hb₁ hb₂
  have htpos : 0 < t := by
    by_contra! h
    have hnon := mul_nonpos_of_nonneg_of_nonpos hp.le h
    linarith only [hnon, hpos, ht]
  have ht1 : 1 ≤ t := by omega
  have hpt := mul_le_mul_of_nonneg_left ht1 hp.le
  rw [mul_one] at hpt
  linarith only [hpt, ht, hle, hsmall]

theorem exact_capacity (n0 n1 B k Q L : ℕ)
    (hQ : Q-1 = 6*(n0+n1)) (hB : B = n1) (hBL : B ≤ L)
    (hk : k+2*L ≤ Q-1) :
    k ≤ 6*n0+4*n1 := by omega

end Erdos552.ShortProgressionOrbit

#print axioms Erdos552.ShortProgressionOrbit.norm_bounds
#print axioms Erdos552.ShortProgressionOrbit.no_norm_collision
#print axioms Erdos552.ShortProgressionOrbit.exact_capacity
