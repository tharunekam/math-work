import E128Session1a4f.Donor

/-! Independent final contracts for the original D0 donor.
The second contract expands the selected mask, occupied mask, and ordered
energy sum. It has no certificate, orientation, or extra domain premise.
Session sess-20261214-0603-1a4f. -/

set_option autoImplicit false

namespace E128Session1a4f.FinalExpected

open scoped BigOperators

theorem original_type :
    W9061604VegaDonors.SparseOn false (W9061604VegaDonors.ImageRegion 0) :=
  E128Session1a4f.d0_literal_core_two_fifths_1a4f

theorem literal_type :
    ∀ w : Fin 14 → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ a : Fin 14 → Bool,
        (∀ i j, a i = true → a j = true →
          ¬W9061604VegaDonors.donorRel false i j) →
        (∑ i, if a i then w i else 0) ≤ 2/5) →
      ((1/2 : ℝ) < ∑ j, if (255 : ℕ).testBit j.val then w j else 0) ∧
        (∀ j, (16383 : ℕ).testBit j.val = false → w j = 0) →
      ∃ t : Fin 14 → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
        (∑ i, t i) = 1/2 ∧
        (∑ i, ∑ j,
          if W9061604VegaDonors.donorRel false i j then t i * t j else 0) ≤ 1/25 :=
  E128Session1a4f.d0_literal_core_two_fifths_1a4f

end E128Session1a4f.FinalExpected
