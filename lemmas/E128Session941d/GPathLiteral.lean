import E128Session941d.GPHeavyPath

/- Session sess-20261214-0559-941d.
Independent literal contract for the original W9061605 heavy-path donor.
The proposition is written independently of the inferred donor theorem type.
Preserves W9061604 certificate/search, W9061605 real proof generation, and
the original Grötzsch/Vega graph authorship. -/

set_option autoImplicit false
noncomputable section

namespace E128Session941d.GPathLiteral

def OriginalEndpoint : Prop :=
  ∀ w : Fin 11 → ℝ,
    (∀ i, 0 ≤ w i) →
    w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 = 1 →
    w 0 + w 2 + w 5 + w 7 ≤ 2 / 5 →
    w 0 + w 3 + w 5 + w 8 ≤ 2 / 5 →
    w 1 + w 3 + w 6 + w 8 ≤ 2 / 5 →
    w 3 + w 5 + w 6 + w 8 ≤ 2 / 5 →
    w 0 + w 5 + w 7 + w 8 ≤ 2 / 5 →
    w 1 + w 4 + w 6 + w 9 ≤ 2 / 5 →
    w 2 + w 4 + w 7 + w 9 ≤ 2 / 5 →
    w 2 + w 5 + w 7 + w 9 ≤ 2 / 5 →
    w 4 + w 6 + w 7 + w 9 ≤ 2 / 5 →
    w 1 + w 6 + w 8 + w 9 ≤ 2 / 5 →
    w 5 + w 6 + w 7 + w 8 + w 9 ≤ 2 / 5 →
    w 0 + w 2 + w 10 ≤ 2 / 5 →
    w 0 + w 3 + w 10 ≤ 2 / 5 →
    w 1 + w 3 + w 10 ≤ 2 / 5 →
    w 1 + w 4 + w 10 ≤ 2 / 5 →
    w 2 + w 4 + w 10 ≤ 2 / 5 →
    1 / 2 ≤ w 0 + w 1 + w 7 + w 9 →
    ∃ h : Fin 11 → ℝ,
      (∀ i, 0 ≤ h i ∧ h i ≤ w i) ∧
      h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 + h 10 = 1 / 2 ∧
      (∃ p : Fin 11, ∀ i : Fin 11, i ≠ p → h i = 0 ∨ h i = w i) ∧
      2 * ((h 0) * (h 1) + (h 1) * (h 2) + (h 2) * (h 3) +
        (h 3) * (h 4) + (h 0) * (h 4) + (h 1) * (h 5) +
        (h 4) * (h 5) + (h 0) * (h 6) + (h 2) * (h 6) +
        (h 1) * (h 7) + (h 3) * (h 7) + (h 2) * (h 8) +
        (h 4) * (h 8) + (h 0) * (h 9) + (h 3) * (h 9) +
        (h 5) * (h 10) + (h 6) * (h 10) + (h 7) * (h 10) +
        (h 8) * (h 10) + (h 9) * (h 10)) ≤ 1 / 25

theorem donor_literal : OriginalEndpoint :=
  GPathReal.heavy_path_sparse_half

end E128Session941d.GPathLiteral
