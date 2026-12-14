import OriginalTenClass
import TenSupportTable

/-!
The original W160 ten-class donor removes the donor premise from the original
59-support Vega16 transport. The selected support-container hypothesis remains.
Original donor, certificate, graph and rounding credit: W160, W9061605 and W17.
Assembly: sess-20261214-0602-3kmy. Native verification is required before use.
-/

namespace E128Session3kmy

open scoped BigOperators

theorem ten_class_target : W160TenSupport.Target := by
  intro w hw hn hind
  exact W160OriginalEvidence.ten_class_sparse_half w hw hn hind

theorem mask_of_ten_class_support (k : Fin 59) (w : W160VegaRounding.V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset W160VegaRounding.V,
      (∀ x ∈ I, ∀ y ∈ I, ¬W160VegaRounding.adj x y) →
      (∑ x ∈ I, w x) < 2/5)
    (support : ∀ i, 0 < w i → W160TenTables.active k i = true) :
    ∃ (I : Finset W160VegaRounding.V) (j : W160VegaRounding.V),
      j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧
      1/2 - (∑ i ∈ I, w i) ≤ w j ∧
      25 * W160VegaRounding.energy (W160VegaRounding.choose w I j) ≤ 1 :=
  W160TenTables.mask_of_table ten_class_target k w hw hn hind support

end E128Session3kmy
