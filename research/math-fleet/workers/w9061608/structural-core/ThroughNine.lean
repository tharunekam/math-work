import CoreTransfer
import Order3
import Order4
import Order5
import Order6
import Order7
import Order8
import Order9

namespace W9061608.StructuralCore
open SimpleGraph W9061608.GraphResolution.LongestGeometry

theorem through_nine {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (many : 3 ≤ Fintype.card V) (few : M.card ≤ 2) (floor : ∀ v, 2 ≤ G.degree v)
    (ordinary : ∀ v ∉ M, 3 ≤ G.degree v)
    (paths : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ 9) :
    ∃ e : Nat, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G := by
  apply dyadic_of_bounded_paths 9 ?_ G M many few floor ordinary paths
  intro n low high
  interval_cases n
  · exact W9061608.GraphResolution.Exposed3.graph_obstruction
  · exact W9061608.GraphResolution.Exposed4.graph_obstruction
  · exact W9061608.GraphResolution.Exposed5.graph_obstruction
  · exact W9061608.GraphResolution.Exposed6.graph_obstruction
  · exact W9061608.GraphResolution.Exposed7.graph_obstruction
  · exact W9061608.GraphResolution.Exposed8.graph_obstruction
  · exact W9061608.GraphResolution.Exposed9.graph_obstruction

end W9061608.StructuralCore
