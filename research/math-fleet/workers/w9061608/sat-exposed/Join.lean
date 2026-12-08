import Order3
import Order4
import Order5
import Order6
import Order7
import Order8
import Order9
import Order10
import Order11
import Order12
import Order13
import Order14

namespace W9061608.GraphResolution.ExposedRange
open W9061608.GraphResolution.LongestGeometry W402.LongestPath SimpleGraph

theorem obstruction (n : Nat) (low : 3 ≤ n) (high : n ≤ 14) : LongestObstruction n := by
  interval_cases n
  · exact W9061608.GraphResolution.Exposed3.graph_obstruction
  · exact W9061608.GraphResolution.Exposed4.graph_obstruction
  · exact W9061608.GraphResolution.Exposed5.graph_obstruction
  · exact W9061608.GraphResolution.Exposed6.graph_obstruction
  · exact W9061608.GraphResolution.Exposed7.graph_obstruction
  · exact W9061608.GraphResolution.Exposed8.graph_obstruction
  · exact W9061608.GraphResolution.Exposed9.graph_obstruction
  · exact W9061608.GraphResolution.Exposed10.graph_obstruction
  · exact W9061608.GraphResolution.Exposed11.graph_obstruction
  · exact W9061608.GraphResolution.Exposed12.graph_obstruction
  · exact W9061608.GraphResolution.Exposed13.graph_obstruction
  · exact W9061608.GraphResolution.Exposed14.graph_obstruction

theorem dyadic_of_longest_through_fourteen {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : V) (xs : List V) (longest : Longest G.Adj xs)
    (low : 3 ≤ xs.length) (high : xs.length ≤ 14)
    (floor : ∀ v, 2 ≤ G.degree v) (exceptions : ∀ v, G.degree v = 2 → v = a ∨ v = b)
    (separated : ∀ x y, G.degree x = 2 → G.degree y = 2 → ¬ G.Adj x y)
    (near : ∀ x y, G.degree x = 2 → G.Adj x y → G.degree y ≤ 3)
    (independent : ∀ x y, 4 ≤ G.degree x → 4 ≤ G.degree y → ¬ G.Adj x y) :
    ∃ e : Nat, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G :=
  force_cycle G a b xs longest (obstruction xs.length low high) floor exceptions separated near independent

end W9061608.GraphResolution.ExposedRange
