import VegaDonors

/-
Session sess-20261211-2255-82f0. Exact full-threshold transfer interface for
the four original alternate-heavy donor rows. The donor theorem is an
explicit premise until the concrete full certificate is kernel-accepted.
The original finite maps, support lift, and rounding argument retain
W9061604/W160/W17/@AmfixXx/@sanchan authorship and attribution.
-/

set_option autoImplicit false

namespace E128Session82f0.FullTransfer

open W160VegaRounding W9061604VegaDonors
open scoped BigOperators

theorem alternateHeavyRows : ∀ k : Fin 13,
    rowDomain k = (3 : Fin 4) ↔ k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 6 := by
  decide +kernel

/-- The original 2/5 independent bound is sufficient after a full donor
theorem is supplied. No additional pushforward bound is assumed here. -/
theorem alternateHeavyRow_of_sparse
    (hdonor : SparseOn true (ImageRegion (3 : Fin 4)))
    (k : Fin 13) (hk : rowDomain k = (3 : Fin 4))
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V,
      (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ x ∈ I, w x) < 2/5)
    (hheavy : 1/2 < ∑ p : Fin 8, w (.inl p))
    (support : ∀ i, 0 < w i → active k i = true) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧
      1/2 - (∑ i ∈ I, w i) ≤ w j ∧
      25 * W160VegaRounding.energy (W160VegaRounding.choose w I j) ≤ 1 := by
  have hmass := push_core_mass k w hw support
  rw [hk] at hmass
  have hzero : ∀ j : X, occupied (3 : Fin 4) j = false →
      W160SupportLift.push (image k) w j = 0 := by
    simpa only [hk] using push_zero_off_image k w hw support
  apply mask_of_support_hom true (ImageRegion (3 : Fin 4)) hdonor
    (image k) w hw hn hind
  · exact ⟨lt_of_lt_of_le hheavy hmass, hzero⟩
  · intro i j edge hi hj
    have h := preserves_edges k i j (support i hi) (support j hj) edge
    simpa [secondDonor, hk, isSecond] using h

end E128Session82f0.FullTransfer
