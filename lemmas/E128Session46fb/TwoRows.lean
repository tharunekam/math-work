import VegaDonors

/-!
# The two original support rows using the second literal-core donor

Session sess-20261214-0605-46fb. This specializes the original W9061604/W160/W17
fiber transport and follows the accepted 82f0 FullTransfer argument, blob
88fbb4f1ed091de3d7cf4509845746236f277f1b. The donor theorem remains an explicit
premise here; these lemmas do not assert the missing donor or universal support
coverage. All original graph, finite-map and rounding authorship is preserved.
-/

set_option autoImplicit false

namespace E128Session46fb.TwoRows

open W160VegaRounding W9061604VegaDonors
open scoped BigOperators

theorem literalCoreRows : ∀ k : Fin 13,
    rowDomain k = (2 : Fin 4) ↔ k = 1 ∨ k = 4 := by
  decide +kernel

/-- The exact original support-container and heavy-core assumptions suffice
after the full, asymmetric second donor theorem is supplied. -/
theorem literalCoreRow_of_sparse
    (hdonor : SparseOn true (ImageRegion (2 : Fin 4)))
    (k : Fin 13) (hk : k = 1 ∨ k = 4)
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V,
      (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ x ∈ I, w x) < 2/5)
    (hheavy : 1/2 < ∑ p : Fin 8, w (.inl p))
    (support : ∀ i, 0 < w i → active k i = true) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧
      1/2 - (∑ i ∈ I, w i) ≤ w j ∧
      25 * W160VegaRounding.energy (W160VegaRounding.choose w I j) ≤ 1 := by
  have hdomain := (literalCoreRows k).mpr hk
  have hmass := push_core_mass k w hw support
  rw [hdomain] at hmass
  have hzero : ∀ j : X, occupied (2 : Fin 4) j = false →
      W160SupportLift.push (image k) w j = 0 := by
    simpa only [hdomain] using push_zero_off_image k w hw support
  apply mask_of_support_hom true (ImageRegion (2 : Fin 4)) hdonor
    (image k) w hw hn hind
  · exact ⟨lt_of_lt_of_le hheavy hmass, hzero⟩
  · intro i j edge hi hj
    have h := preserves_edges k i j (support i hi) (support j hj) edge
    simpa [secondDonor, hdomain, isSecond] using h

end E128Session46fb.TwoRows
