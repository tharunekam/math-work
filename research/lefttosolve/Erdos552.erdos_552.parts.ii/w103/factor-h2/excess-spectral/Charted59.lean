import ChartRows59
import Partition59

namespace Ramsey552.Charted59
open EdgePentagons RegularOrders HostDeletion CycleCharts Rows59 ChartQuotient59 ListQuotient59

/-- The final contradiction depends only on the original regular graph,
its class labels, and full charts of the actual leave. -/
theorem impossible {h : Nat} (G : Graph (Fin 59)) (reg : Degree G 8)
    (o : Fin 59→Fin h) (len : Fin h→Nat) (C : ∀i,Chart G o i (len i)) : False := by
  have valid := sorted_part len (fun i=>at_least_three (C i)) (sum_lengths C)
  have no := Partition59.no_partition valid
  have yes := all_rows G reg o len C
  rw [no] at yes
  contradiction

#print axioms impossible
end Ramsey552.Charted59
