import E128Session46fb.Reflection
import E128Session46fb.TwoRows

/- Independent conditional contracts. Neither the oriented donor in the first
theorem nor the full donor in the last theorem is supplied by these checks.
Original graph, core, support, and ordered energy definitions are fixed by the
unchanged cab699 source inputs, independent of the new proof definitions. -/
set_option autoImplicit false

namespace E128Expected46fb
open scoped BigOperators

theorem reflection_permutation (i : Fin 14) :
    _root_.E128Session46fb.Reflection.rho i =
      (![5, 4, 3, 2, 1, 0, 7, 6, 12, 11, 10, 9, 8, 13] : Fin 14 → Fin 14) i := rfl

theorem reflection_type :
    (∀ v : Fin 14 → ℝ,
      (∀ i, 0 ≤ v i) → (∑ i, v i) = 1 →
      (∀ a : Fin 14 → Bool,
        (∀ i j, a i = true → a j = true →
          ¬ _root_.W9061604VegaDonors.donorRel true i j) →
        (∑ i, if a i then v i else 0) ≤ (2 / 5 : ℝ)) →
      (((1 / 2 : ℝ) < ∑ j : Fin 14,
          if _root_.W9061604VegaDonors.selected (2 : Fin 4) j then v j else 0) ∧
        (∀ j, _root_.W9061604VegaDonors.occupied (2 : Fin 4) j = false → v j = 0)) ∧
        v 5 ≤ v 0 →
      ∃ t : Fin 14 → ℝ,
        (∀ i, 0 ≤ t i ∧ t i ≤ v i) ∧ (∑ i, t i) = (1 / 2 : ℝ) ∧
        _root_.W160Interpolation.edge (_root_.W9061604VegaDonors.donorRel true) t t
          ≤ (1 / 25 : ℝ)) →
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
  exact _root_.E128Session46fb.Reflection.sparse_of_oriented

theorem original_two_rows : ∀ k : Fin 13,
    _root_.W9061604VegaDonors.rowDomain k = (2 : Fin 4) ↔ k = 1 ∨ k = 4 := by
  exact _root_.E128Session46fb.TwoRows.literalCoreRows

theorem conditional_two_row_transfer
    (hdonor : ∀ v : Fin 14 → ℝ,
      (∀ i, 0 ≤ v i) → (∑ i, v i) = 1 →
      (∀ a : Fin 14 → Bool,
        (∀ i j, a i = true → a j = true →
          ¬ _root_.W9061604VegaDonors.donorRel true i j) →
        (∑ i, if a i then v i else 0) ≤ (2 / 5 : ℝ)) →
      ((1 / 2 : ℝ) < ∑ j : Fin 14,
          if _root_.W9061604VegaDonors.selected (2 : Fin 4) j then v j else 0) ∧
        (∀ j, _root_.W9061604VegaDonors.occupied (2 : Fin 4) j = false → v j = 0) →
      ∃ t : Fin 14 → ℝ,
        (∀ i, 0 ≤ t i ∧ t i ≤ v i) ∧ (∑ i, t i) = (1 / 2 : ℝ) ∧
        _root_.W160Interpolation.edge (_root_.W9061604VegaDonors.donorRel true) t t
          ≤ (1 / 25 : ℝ))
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
  exact _root_.E128Session46fb.TwoRows.literalCoreRow_of_sparse
    hdonor k hk w hw hn hind hheavy support

end E128Expected46fb
