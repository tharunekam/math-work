import E128Session1a4f.NumericBridge

/-! Independent literal contracts for the conditional D0 source bridge.
The finite CheckTree premise is explicit in every tree contract.
This module does not assert that any concrete tree passes its check. -/

set_option autoImplicit false

namespace E128Session1a4f.DomainHosted.Expected

open scoped BigOperators
open E128Session1a4f

theorem source_tree_exact (tree : Compact.ProofTree 22)
    (checked : Compact.CheckTree Domain.baseSystem Domain.graph tree) :
    W9061604VegaDonors.SparseOn false (W9061604VegaDonors.ImageRegion 0) :=
  Domain.sparseOn_of_tree tree checked

theorem numeric_tree_exact (tree : Compact.ProofTree 22)
    (checked : Compact.CheckTree Numeric.baseSystem Numeric.graph tree) :
    W9061604VegaDonors.SparseOn false (W9061604VegaDonors.ImageRegion 0) :=
  Domain.sparseOn_of_numeric_tree tree checked

theorem expanded_exact (tree : Compact.ProofTree 22)
    (checked : Compact.CheckTree Numeric.baseSystem Numeric.graph tree) :
    ∀ w : Fin 14 → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ a : Fin 14 → Bool,
        (∀ i j, a i = true → a j = true →
          ¬W9061604VegaDonors.donorRel false i j) →
        (∑ i, if a i then w i else 0) ≤ 2/5) →
      W9061604VegaDonors.ImageRegion 0 w →
      ∃ t : Fin 14 → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
        (∑ i, t i) = 1/2 ∧
        W160Interpolation.edge (W9061604VegaDonors.donorRel false) t t ≤ 1/25 :=
  Domain.sparseOn_of_numeric_tree tree checked

end E128Session1a4f.DomainHosted.Expected
