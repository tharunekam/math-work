import PageCheck
namespace W40FinPage
open W40PackedBoard

private def ps := W40Grouped.pages true true 3 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
def materialized : (i : Fin 2) → {ys : W40PageCheck.Page // W40PageCheck.lookup ps i = ys} := by
  iterate 2
    apply Fin.cases
    · refine ⟨?_, ?_⟩
      rotate_left
      conv => lhs; reduce
  exact fun i => Fin.elim0 i

#print axioms materialized
end W40FinPage
