import Mathlib

namespace OeisA271648

/-- The zero-based value of `21 ⊕ ⋯ ⊕ 21` at position `i`. -/
def pairPatternRank (i : ℕ) : ℕ := 2 * (i / 2) + (1 - i % 2)

/-- The selected positions give a subsequence with the relative order of
`n` consecutive decreasing pairs, each smaller than every later pair. -/
def ContainsPairs (n : ℕ) (π : Equiv.Perm (Fin (2 * n + 3))) : Prop :=
  ∃ e : Fin (2 * n) → Fin (2 * n + 3), StrictMono e ∧
    ∀ i j, π (e i) < π (e j) ↔ pairPatternRank i.val < pairPatternRank j.val

/-- Count the host permutations themselves. Multiple embeddings contribute once. -/
noncomputable def countHosts (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * n + 3)) =>
    ContainsPairs n π).card

/-- Shar's conjecture, with the rational polynomial cleared of its denominator 3. -/
def SourceConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    3 * countHosts n =
      32 * n ^ 6 + 96 * n ^ 5 + 80 * n ^ 4 + 16 * n ^ 3 +
      38 * n ^ 2 + 59 * n + 39

end OeisA271648
