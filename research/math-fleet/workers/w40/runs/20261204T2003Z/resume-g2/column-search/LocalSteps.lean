import ColumnSolver

namespace W40ColumnSolver
open W40MaskSolver

theorem leaf_ok {g : Index} {s : State} (h : propagate g 2081 s = none) :
    search g s .leaf = true := by simp [search,h]

theorem node_ok {g : Index} {s t : State} {i : Nat} {a b : Plan}
    (h : propagate g 2081 s = some t)
    (yes : search g (add g t (flip i)) a = true)
    (no : search g (add g t i) b = true) : search g s (.node i a b) = true := by
  simp only [search,h,yes,no,Bool.and_self]
end W40ColumnSolver
