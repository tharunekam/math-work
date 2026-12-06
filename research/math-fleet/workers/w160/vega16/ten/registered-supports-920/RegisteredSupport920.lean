import OriginalTenClass
import TenSupportTable

namespace W160OriginalEvidence

open W160VegaRounding
open scoped BigOperators

theorem registered_mask_on_table_support (k : Fin 59) (w : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬adj x y) → (∑ x ∈ I, w x) < 2/5)
    (support : ∀ i, 0 < w i → W160TenTables.active k i = true) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧
      1/2 - (∑ i ∈ I, w i) ≤ w j ∧ 25 * energy (choose w I j) ≤ 1 :=
  W160TenTables.mask_of_table ten_class_sparse_half k w hw hn hind support

end W160OriginalEvidence
