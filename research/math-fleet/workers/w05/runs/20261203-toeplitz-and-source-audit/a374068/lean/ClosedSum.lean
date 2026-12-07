import Mathlib

namespace ToeplitzAudit

private def integerRow (i j : ℕ) : ℤ :=
  ([0, 2, 3, 5, 7, 11, 13] : List ℤ).getD (i - j + (j - i)) 0

private def subsetSum (n : ℕ) : ℤ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
    (-1 : ℤ) ^ s.card * ∏ i : Fin n, ∑ j ∈ sᶜ, integerRow j.val i.val

example : subsetSum 4 = 529 := by decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
example : subsetSum 7 = 75568846 := by decide

end ToeplitzAudit
