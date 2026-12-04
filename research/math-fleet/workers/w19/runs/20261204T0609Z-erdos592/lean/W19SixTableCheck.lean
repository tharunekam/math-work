/- SPDX-License-Identifier: Apache-2.0 -/
import W19SixGapTables
import W19AnalyticCover
import W19SixResidualData

namespace W19SixTableAnalysis
open W19PhysicalRecordTable

/-- Acceptance by a proved template or an exact indexed residual record pair. -/
def test (l r : Table) : Bool :=
  W19AnalyticCover.recognizes (heights l) (heights r) || W19SixResidualData.«matches» l r

def rowOK (l : Table) : Bool := (W19TableEnumeration.tables 5).all (test l)

theorem from_row {l r : Table} (hl : rowOK l=true) (hr : r∈W19TableEnumeration.tables 5) :
    W19AnalyticCover.recognizes (heights l) (heights r)=true ∨
      W19SixResidualData.«matches» l r=true := by
  simpa only [test, Bool.or_eq_true] using List.all_eq_true.mp hl r hr
end W19SixTableAnalysis
