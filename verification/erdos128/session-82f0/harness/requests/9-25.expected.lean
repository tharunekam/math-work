import E128Session82f0.D1Bind

/- Exact conditional donor support contract; not the full Erdős 128 statement. -/
namespace E128Expected82f0
open W9061604VegaDonors
open scoped BigOperators

theorem exact_type :
    SparseOn true (fun w =>
      ImageRegion (3 : Fin 4) w ∧
      ∀ a : X → Bool,
        (∀ i j, a i = true → a j = true → ¬ donorRel true i j) →
        (∑ i, if a i then w i else 0) ≤ (9 / 25 : ℝ)) := by
  exact E128Session82f0.alternateHeavySparse

end E128Expected82f0
