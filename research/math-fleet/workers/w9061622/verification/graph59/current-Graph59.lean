import LeaveComponents
import Charted59

/-! Order 59 is impossible at degree eight. Tripodo proved the stronger nonexistence
of a symmetric configuration with these parameters. Here the leave cycles
and quotient rows come from the given simple graph. -/
namespace Ramsey552.Graph59
open EdgePentagons RegularOrders CycleCharts

theorem impossible (G : Graph (Fin 59)) (regular : Degree G 8) : False := by
  classical
  let H := LeaveComponents.graph G
  let h := Nat.card H.ConnectedComponent
  let e : H.ConnectedComponent ≃ Fin h := Finite.equivFinOfCardEq rfl
  let o (x : Fin 59) := e (H.connectedComponentMk x)
  have charts (i : Fin h) : ∃ d, Nonempty (Chart G o i d) :=
    LeaveComponents.chart G regular (by decide) e i
  let len (i : Fin h) := Classical.choose (charts i)
  let C (i : Fin h) : Chart G o i (len i) := Classical.choice (Classical.choose_spec (charts i))
  exact Charted59.impossible G regular o len C

#print axioms impossible
end Ramsey552.Graph59
