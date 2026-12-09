prelude
import Support26407PredecessorForcing
import Support26407BCDEForce90424351

namespace Support26407BCDESuccessor
open Support26407DirectMasks Support26407PredecessorForcing

/-- On the Y arm the presence of B, C, D and E suffices to force 90424351.
The membership of the other two named candidates is unrestricted. -/
theorem force90424351 {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (base : anchors .y ⊆ V) (b : 13520383 ∈ V) (c : 13676287 ∈ V)
    (d : 13770751 ∈ V) (e : 16777183 ∈ V) : 90424351 ∈ V := by
  have known := add_known (add_known (add_known (add_known base b) c) d) e
  exact force h (by decide +kernel) known Support26407BCDEForce90424351.checked

#print axioms force90424351
end Support26407BCDESuccessor
