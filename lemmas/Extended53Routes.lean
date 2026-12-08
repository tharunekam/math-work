prelude
import Level18RouteSection0
import Level18RouteSection1
import Level18RouteSection2
import Level18RouteSection3

/-! All 263 original successor routes and their terminal obstructions. -/
namespace Extended53Routes
open Level18RouteCriterion

set_option maxRecDepth 16000

open Level18RouteRows

def rows : List Row := section0 ++ section1 ++ section2 ++ section3

theorem valid_rows : rows.all valid = true := by
  simp only [rows, List.all_append, valid_section0, valid_section1, valid_section2, valid_section3, Bool.and_self]

theorem certified : rows.all valid = true := valid_rows

/-- Every listed seed contradicts presence under the ordinary-prime supplier rules. -/
theorem excludes {E P : Nat → Prop} (rules : Rules E P)
    (ordinary : ∀ w ∈ rows, ∀ p ∈ localVertices w, E p)
    (w : Row) (hw : w ∈ rows) : ¬ P w.seed :=
  forbids_seed rules w (ordinary w hw) (List.all_eq_true.mp certified w hw)

end Extended53Routes
