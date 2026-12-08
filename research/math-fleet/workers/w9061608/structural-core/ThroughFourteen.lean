import CoreTransfer
import Join

namespace W9061608.StructuralCore
open SimpleGraph

theorem dyadic_if_every_simple_path_has_at_most_fourteen_vertices
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (many : 3 ≤ Fintype.card V) (few : M.card ≤ 2) (floor : ∀ v, 2 ≤ G.degree v)
    (ordinary : ∀ v ∉ M, 3 ≤ G.degree v)
    (paths : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ 14) :
    ∃ e : Nat, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G :=
  dyadic_of_bounded_paths 14 W9061608.GraphResolution.ExposedRange.obstruction G M many few floor ordinary paths

end W9061608.StructuralCore
