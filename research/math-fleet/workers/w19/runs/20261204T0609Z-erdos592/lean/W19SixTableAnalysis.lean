/- SPDX-License-Identifier: Apache-2.0 -/
import W19SixTablePart0
import W19SixTablePart1
import W19SixTablePart2
import W19SixTablePart3
import W19SixTablePart4
import W19SixTablePart5
import W19SixTablePart6
import W19SixTablePart7
import W19SixTablePart8

namespace W19SixTableAnalysis
open W19PhysicalRecordTable

set_option maxRecDepth 8192 in
private theorem enumeration : W19TableEnumeration.tables 6 =
    W19SixTablePart0.rows ++
    W19SixTablePart1.rows ++
    W19SixTablePart2.rows ++
    W19SixTablePart3.rows ++
    W19SixTablePart4.rows ++
    W19SixTablePart5.rows ++
    W19SixTablePart6.rows ++
    W19SixTablePart7.rows ++
    W19SixTablePart8.rows := rfl

theorem checked : (W19TableEnumeration.tables 6).all rowOK=true := by
  rw [enumeration]
  simp only [List.all_append,Bool.true_and,
    W19SixTablePart0.coverage,
    W19SixTablePart1.coverage,
    W19SixTablePart2.coverage,
    W19SixTablePart3.coverage,
    W19SixTablePart4.coverage,
    W19SixTablePart5.coverage,
    W19SixTablePart6.coverage,
    W19SixTablePart7.coverage,
    W19SixTablePart8.coverage]

/-- All 19,683 positive physical table pairs with six and five leaves, respectively. -/
theorem split {l r : Table} (hl : Positive l) (hr : Positive r)
    (nl : leafCount l=6) (nr : leafCount r=5) :
    W19AnalyticCover.recognizes (heights l) (heights r)=true ∨
      W19SixResidualData.«matches» l r=true := by
  have leftMem : l∈W19TableEnumeration.tables 6 := nl ▸ W19TableEnumeration.complete hl
  have rightMem : r∈W19TableEnumeration.tables 5 := nr ▸ W19TableEnumeration.complete hr
  exact from_row (List.all_eq_true.mp checked l leftMem) rightMem

/-- Attach the actual analytic certificate or the actual residual certificate, preserving both
complete physical records. The indexed residual word store can be supplied separately. -/
theorem entry_of_split {l r : Table} (hl : Positive l) (hr : Positive r)
    (nl : leafCount l=6) (nr : leafCount r=5)
    (residual : W19SixResidualData.«matches» l r=true →
      ∃ e : W19CertifiedCover.Entry, W19CertifiedCover.Checks e=true ∧
        e.leftRecord=digits l ∧ e.rightRecord=digits r) :
    ∃ e : W19CertifiedCover.Entry, W19CertifiedCover.Checks e=true ∧
      e.leftRecord=digits l ∧ e.rightRecord=digits r := by
  rcases split hl hr nl nr with analytic | hit
  · have ll : (heights l).length=5 := by rw [lengths,nl]
    have rr : (heights r).length=4 := by rw [lengths,nr]
    have nonempty : heights l≠[] := fun h => by simp [h] at ll
    obtain ⟨e,valid,left,right⟩ := W19AnalyticCover.entry (heights l) (heights r) analytic
      (by omega) nonempty
    exact ⟨e,valid,left.trans (record_of_positive_count l hl (by omega)).symm,
      right.trans (record_of_positive_count r hr (by omega)).symm⟩
  · exact residual hit
end W19SixTableAnalysis
