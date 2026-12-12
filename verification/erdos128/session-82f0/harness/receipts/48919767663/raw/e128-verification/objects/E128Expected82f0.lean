import E128Session82f0.FullTransfer

/- Independent literal full-threshold four-row transfer contract.
The full donor assertion is an explicit hypothesis. It is not proved here.
Every graph, map, support and rounding name is from the pinned originals. -/
set_option autoImplicit false

namespace E128Expected82f0
open scoped BigOperators

/-- Exact original donor semantics and the four explicit source rows. -/
theorem exact_type
    (hdonor : ∀ v : Fin 14 → ℝ,
      (∀ i, 0 ≤ v i) → (∑ i, v i) = 1 →
      (∀ a : Fin 14 → Bool,
        (∀ i j, a i = true → a j = true →
          ¬ W9061604VegaDonors.donorRel true i j) →
        (∑ i, if a i then v i else 0) ≤ (2 / 5 : ℝ)) →
      ((1 / 2 : ℝ) < ∑ j : Fin 14,
          if W9061604VegaDonors.selected (3 : Fin 4) j then v j else 0) ∧
        (∀ j, W9061604VegaDonors.occupied (3 : Fin 4) j = false → v j = 0) →
      ∃ t : Fin 14 → ℝ,
        (∀ i, 0 ≤ t i ∧ t i ≤ v i) ∧ (∑ i, t i) = 1 / 2 ∧
        W160Interpolation.edge (W9061604VegaDonors.donorRel true) t t ≤ 1 / 25)
    (k : Fin 13) (hk : k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 6)
    (w : (Fin 8 ⊕ Fin 8) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset (Fin 8 ⊕ Fin 8),
      (∀ x ∈ I, ∀ y ∈ I, ¬ W160VegaRounding.adj x y) →
      (∑ x ∈ I, w x) < (2 / 5 : ℝ))
    (hheavy : (1 / 2 : ℝ) < ∑ p : Fin 8, w (Sum.inl p))
    (support : ∀ i, 0 < w i → W9061604VegaDonors.active k i = true) :
    ∃ (I : Finset (Fin 8 ⊕ Fin 8)) (j : Fin 8 ⊕ Fin 8),
      j ∉ I ∧ (∑ i ∈ I, w i) ≤ (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) - (∑ i ∈ I, w i) ≤ w j ∧
      25 * W160VegaRounding.energy (W160VegaRounding.choose w I j) ≤ 1 := by
  have hd : W9061604VegaDonors.SparseOn true
      (W9061604VegaDonors.ImageRegion (3 : Fin 4)) := hdonor
  have hrow : W9061604VegaDonors.rowDomain k = (3 : Fin 4) :=
    (E128Session82f0.FullTransfer.alternateHeavyRows k).2 hk
  exact E128Session82f0.FullTransfer.alternateHeavyRow_of_sparse
    hd k hrow w hw hn hind hheavy support

end E128Expected82f0
