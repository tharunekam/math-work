import E128Session1a4f.Domain
import E128Session1a4f.Numeric.Common

/-! Exact finite comparison between the independently tabulated certificate
domain and the unchanged original donor definition. Session sess-20261214-0603-1a4f. -/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace E128Session1a4f.Domain

open Compact

private theorem graph_ext {g h : Graph} (ha : g.adj = h.adj) : g = h := by
  cases g
  cases h
  cases ha
  rfl

private theorem system_ext {r : ℕ} {s t : LinearSystem r}
    (ha : s.row = t.row) (hb : s.beta = t.beta) : s = t := by
  cases s
  cases t
  cases ha
  cases hb
  rfl

set_option maxHeartbeats 0 in
theorem numeric_graph_eq : Numeric.graph = graph := by
  apply graph_ext
  have finite : ∀ i j, Numeric.graph.adj i j = graph.adj i j := by decide +kernel
  exact funext (fun i => funext (finite i))

set_option maxHeartbeats 0 in
theorem numeric_system_eq : Numeric.baseSystem = baseSystem := by
  apply system_ext
  · have finite : ∀ j i, Numeric.baseSystem.row j i = baseSystem.row j i := by
      decide +kernel
    exact funext (fun j => funext (finite j))
  · have finite : ∀ j, Numeric.baseSystem.beta j = baseSystem.beta j := by
      decide +kernel
    exact funext finite

theorem sparseOn_of_numeric_ordered
    (ordered : ∀ w : W, (∀ i, 0 ≤ w i) → Numeric.baseSystem.Holds w →
      Good Numeric.graph w) :
    W9061604VegaDonors.SparseOn false (W9061604VegaDonors.ImageRegion 0) := by
  apply sparseOn_of_ordered
  simpa only [numeric_system_eq, numeric_graph_eq] using ordered

theorem sparseOn_of_numeric_tree (tree : ProofTree 22)
    (checked : CheckTree Numeric.baseSystem Numeric.graph tree) :
    W9061604VegaDonors.SparseOn false (W9061604VegaDonors.ImageRegion 0) := by
  apply sparseOn_of_tree tree
  simpa only [numeric_system_eq, numeric_graph_eq] using checked

end E128Session1a4f.Domain
