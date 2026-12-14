import E128Session941d.GPathLiteral
import E128Session82f0.GPathSupport.Bridge

/- Session sess-20261214-0559-941d.
Discharge the exact donor premise in the accepted session-82f0 support adapter.
W160's fourteen support maps, fiber lift and W17 rounding are unchanged.
The selected positive-support container remains an explicit hypothesis. -/

set_option autoImplicit false
noncomputable section

namespace E128Session941d.GPathAdapter
open W160VegaRounding
open scoped BigOperators

theorem literal_iff_adapter :
    E128Session941d.GPathLiteral.OriginalEndpoint ↔
      E128Session82f0.GPathSupport.Endpoint := by
  rfl

theorem endpoint : E128Session82f0.GPathSupport.Endpoint :=
  literal_iff_adapter.mp E128Session941d.GPathLiteral.donor_literal

theorem mask_of_gpath_table
    (k : Fin 14) (w : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V,
      (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ x ∈ I, w x) < 2 / 5)
    (hheavy : 1 / 2 < ∑ p : Fin 8, w (.inl p))
    (support : ∀ i, 0 < w i →
      E128Session82f0.GPathSupport.gActive k i = true) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1 / 2 ∧
      1 / 2 - (∑ i ∈ I, w i) ≤ w j ∧
      25 * W160VegaRounding.energy (W160VegaRounding.choose w I j) ≤ 1 := by
  exact E128Session82f0.GPathSupport.mask_of_gpath_table
    endpoint k w hw hn hind hheavy support

end E128Session941d.GPathAdapter
