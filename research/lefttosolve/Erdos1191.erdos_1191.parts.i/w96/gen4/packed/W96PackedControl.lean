import W96PackedTree

/-! Positive and negative controls independent of the large witness. -/

namespace W96PackedControl

open W96PackedTree

private def good : Tree := .node 3 (.node 1 .leaf .leaf) (.node 4 .leaf .leaf)
private def mirror : Tree := .node 6 (.node 4 .leaf .leaf) (.node 1 .leaf .leaf)
private def repeated : Tree := .node 1 .leaf (.node 1 .leaf .leaf)

theorem accepted : check good mirror 7 3 3 = true := by decide +kernel

theorem rejected : check repeated repeated 2 2 1 = false := by decide +kernel

theorem canonical : IsSidon {x : ℕ | x ∈ good.marks} := by
  apply isSidon_of_check good mirror 7 3 3
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp [good,Tree.marks] at hx
    omega
  · decide +kernel
  · exact accepted

end W96PackedControl
