import NoTwoDegree

/-! Rooted side moments grouped by the occupancy of the opposite parallel pair. -/

open SimpleGraph
open scoped Classical

namespace MathFleet.W58.OppositePairMoments

open MathFleet.W58.NoTwoDegree

abbrev Vertex (n : ℕ) := Fin n → Bool

private def sign (a : ℕ) : ℤ := 2 * (a : ℤ) - 1

/-- Sum over the four choices of a marked side. The other direction's two
parallel edges are required to have total size k. -/
def marked (k a b c d : ℕ) : ℤ :=
  (if a + d = k then sign b + sign c else 0) +
  (if b + c = k then sign a + sign d else 0)

def parallelTwo (a b c d : ℕ) : ℤ :=
  if (a = 1 ∧ d = 1 ∧ b = 0 ∧ c = 0) ∨
    (a = 0 ∧ d = 0 ∧ b = 1 ∧ c = 1) then 1 else 0

def sizeFlag (s a b c d : ℕ) : ℤ := if a + b + c + d = s then 1 else 0

theorem four_side_table (a b c d : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (hd : d ≤ 1) :
    marked 0 a b c d = 2 * parallelTwo a b c d - 4 * sizeFlag 0 a b c d ∧
    marked 1 a b c d = 2 * (sizeFlag 3 a b c d - sizeFlag 1 a b c d) ∧
    marked 2 a b c d = 4 * sizeFlag 4 a b c d - 2 * parallelTwo a b c d := by
  have h₁ : a = 0 ∨ a = 1 := by omega
  have h₂ : b = 0 ∨ b = 1 := by omega
  have h₃ : c = 0 ∨ c = 1 := by omega
  have h₄ : d = 0 ∨ d = 1 := by omega
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    rcases h₃ with rfl | rfl <;> rcases h₄ with rfl | rfl <;> decide

/-- These are the physical four edge flags in the order used by `face`. -/
theorem physical_table {n : ℕ} (H : SimpleGraph (Vertex n)) (x : Vertex n) (i j : Fin n) :
    let a := edge H x i
    let b := edge H x j
    let c := edge H (flip x i) j
    let d := edge H (flip x j) i
    marked 0 a b c d = 2 * parallelTwo a b c d - 4 * sizeFlag 0 a b c d ∧
    marked 1 a b c d = 2 * (sizeFlag 3 a b c d - sizeFlag 1 a b c d) ∧
    marked 2 a b c d = 4 * sizeFlag 4 a b c d - 2 * parallelTwo a b c d := by
  exact four_side_table _ _ _ _ (edge_le_one H x i) (edge_le_one H x j)
    (edge_le_one H (flip x i) j) (edge_le_one H (flip x j) i)

#print axioms four_side_table
#print axioms physical_table

end MathFleet.W58.OppositePairMoments
