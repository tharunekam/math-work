import OMAStatements.S_oeis_a087597

namespace W9061561.TriangularPairs

open OMA.S_oeis_a087597

def triangle (i : ℕ) : ℕ := i * (i + 1) / 2

/-- A finite witness consists of the two triangular indices and one decimal calculation. -/
theorem member_of_pair (i j : ℕ) (h : a040115 (triangle i) = triangle j) :
    triangle i ∈ a087597Set :=
  ⟨⟨i, rfl⟩, ⟨j, h⟩⟩

/-- Unbounded input triangles with witnessed output indices suffice for the registered root. -/
theorem infinite_of_unbounded_pairs
    (family : ∀ K : ℕ, ∃ i j : ℕ, K ≤ triangle i ∧ a040115 (triangle i) = triangle j) :
    a087597Set.Infinite := by
  intro finite
  obtain ⟨B, hB⟩ := finite.bddAbove
  obtain ⟨i, j, large, paired⟩ := family (B + 1)
  have bounded : triangle i ≤ B := hB (member_of_pair i j paired)
  omega

end W9061561.TriangularPairs
