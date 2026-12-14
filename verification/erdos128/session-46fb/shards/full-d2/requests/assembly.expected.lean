import E128Session46fb.D2FullResult

/- Independent original-source contract. The graph and maps come from unchanged
cab699 inputs. No generated domain, independent-bound, or energy abbreviation
determines the target below. This contract states the full 2/5 donor only. -/
set_option autoImplicit false

namespace E128Expected46fb
open scoped BigOperators

theorem literal_core_mask :
    (∀ j : Fin 14,
      _root_.W9061604VegaDonors.selected (2 : Fin 4) j = decide (j.val < 8)) ∧
    (∀ j : Fin 14, _root_.W9061604VegaDonors.occupied (2 : Fin 4) j = true) := by
  decide +kernel

theorem exact_donor :
    ∀ w : Fin 14 → ℝ,
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ a : Fin 14 → Bool,
        (∀ i j, a i = true → a j = true →
          ¬ _root_.W9061604VegaDonors.donorRel true i j) →
        (∑ i, if a i then w i else 0) ≤ (2 / 5 : ℝ)) →
      ((1 / 2 : ℝ) < ∑ j : Fin 14,
          if _root_.W9061604VegaDonors.selected (2 : Fin 4) j then w j else 0) ∧
        (∀ j, _root_.W9061604VegaDonors.occupied (2 : Fin 4) j = false → w j = 0) →
      ∃ t : Fin 14 → ℝ,
        (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧ (∑ i, t i) = (1 / 2 : ℝ) ∧
        _root_.W160Interpolation.edge (_root_.W9061604VegaDonors.donorRel true) t t
          ≤ (1 / 25 : ℝ) := by
  exact _root_.E128Session46fb.D2FullResult.donor

theorem exact_registered_donor :
    _root_.W9061604VegaDonors.SparseOn true
      (_root_.W9061604VegaDonors.ImageRegion (2 : Fin 4)) := by
  exact _root_.E128Session46fb.D2FullResult.donor

theorem exact_rows : ∀ k : Fin 13,
    _root_.W9061604VegaDonors.rowDomain k = (2 : Fin 4) ↔ k = 1 ∨ k = 4 := by
  decide +kernel

theorem exact_transfer
    (k : Fin 13) (hk : k = 1 ∨ k = 4)
    (w : (Fin 8 ⊕ Fin 8) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset (Fin 8 ⊕ Fin 8),
      (∀ x ∈ I, ∀ y ∈ I, ¬ _root_.W160VegaRounding.adj x y) →
      (∑ x ∈ I, w x) < (2 / 5 : ℝ))
    (hheavy : (1 / 2 : ℝ) < ∑ p : Fin 8, w (Sum.inl p))
    (support : ∀ i, 0 < w i → _root_.W9061604VegaDonors.active k i = true) :
    ∃ (I : Finset (Fin 8 ⊕ Fin 8)) (j : Fin 8 ⊕ Fin 8),
      j ∉ I ∧ (∑ i ∈ I, w i) ≤ (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) - (∑ i ∈ I, w i) ≤ w j ∧
      25 * _root_.W160VegaRounding.energy (_root_.W160VegaRounding.choose w I j) ≤ 1 := by
  exact _root_.E128Session46fb.D2FullResult.rows k hk w hw hn hind hheavy support

end E128Expected46fb
