import Mathlib

namespace FleetHelpers.AtomThreshold

theorem sink_face_budget {price outgoing completing floor endpoint total : ℝ}
    (hp : 0 ≤ price) (hsub : completing ≤ outgoing)
    (hrow : price * outgoing ≤ total * floor)
    (hfloor : floor ≤ endpoint) (ht : 0 ≤ total) :
    price * completing ≤ total * endpoint := by
  calc
    price * completing ≤ price * outgoing := mul_le_mul_of_nonneg_left hsub hp
    _ ≤ total * floor := hrow
    _ ≤ total * endpoint := mul_le_mul_of_nonneg_left hfloor ht

theorem low_price_prefix {c k s j u : ℝ}
    (hs : 0 ≤ s) (hk : 0 ≤ k) (hck : c ≤ k)
    (hj : j ≤ s * (1 - s)) (hcu : k ≤ c * u) :
    k * (j + s^2 / 2) ≤ c * (j + s * (u - 1 + s)) := by
  have hbound := mul_nonneg (sub_nonneg.mpr hck) (sub_nonneg.mpr hj)
  have hscale := mul_nonneg hs (sub_nonneg.mpr hcu)
  have hsquare := mul_nonneg hk (sq_nonneg s)
  nlinarith only [hbound, hscale, hsquare]

theorem atom_price_cases {p s u k : ℝ}
    (hk0 : 0 ≤ k) (hu : 0 < u) (hk : k ≤ p) (hscale : k ≤ p * s) :
    k ≤ min p (p * s / u) ∨
      (1 ≤ u ∧ k ≤ min p (p * s / u) * u) := by
  by_cases h : k ≤ p * s / u
  · exact Or.inl (le_min hk h)
  · have hsmall : p * s / u < k := lt_of_not_ge h
    have hmin : min p (p * s / u) = p * s / u :=
      min_eq_right (le_trans hsmall.le hk)
    have hproduct : p * s < k * u := (div_lt_iff₀ hu).mp hsmall
    refine Or.inr ⟨?_, ?_⟩
    · by_contra! hunit
      nlinarith only [hproduct, hscale,
        mul_nonneg hk0 (sub_nonneg.mpr hunit.le)]
    · rw [hmin, div_mul_cancel₀ _ hu.ne']
      exact hscale

end FleetHelpers.AtomThreshold
