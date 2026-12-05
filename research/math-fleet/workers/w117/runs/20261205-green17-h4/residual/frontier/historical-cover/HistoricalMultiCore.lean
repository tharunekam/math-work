import CaseTree
import SparseCore

namespace Green17Bridge.Historical

open Green17Bridge.Sparse

structure Multipath where
  guard : List (Literal Nat)
  origins : List Origin
  trace : List RUP.Step

def Multipath.hasOrigins (d : Multipath) : Bool :=
  d.origins.all (Origin.valid d.guard)

def Multipath.replays (d : Multipath) : Bool :=
  RUP.replay (formula d.origins).clauses d.trace

theorem exclude_multipath_group (group : List Multipath)
    (valid : group.all Multipath.hasOrigins = true)
    (verified : group.all Multipath.replays = true) :
    ∀ cube ∈ group.map Multipath.guard, ExcludesCube counterexampleCNF cube := by
  intro cube hm
  obtain ⟨d, h, rfl⟩ := List.mem_map.mp hm
  exact exclude d.origins d.guard d.trace (List.all_eq_true.mp valid d h)
    (List.all_eq_true.mp verified d h)

end Green17Bridge.Historical
