import Std

namespace PentominoCornerPairs

abbrev Point := Nat × Nat

structure Obstruction where
  first : Point
  second : Point
  blocked : Point
  deriving DecidableEq

/-- Membership in the horizontal or vertical arm of the official V. -/
def Hits (i j a b : Nat) (p : Point) : Prop :=
  (p.1 = i + 2*a ∧ j ≤ p.2 ∧ p.2 ≤ j+2) ∨
  (p.2 = j + 2*b ∧ i ≤ p.1 ∧ p.1 ≤ i+2)

def obstructions : List Obstruction :=
  [⟨(0,1), (1,0), (0,0)⟩,
   ⟨(0,1), (2,0), (0,0)⟩,
   ⟨(0,1), (2,1), (0,0)⟩,
   ⟨(0,1), (2,2), (0,0)⟩,
   ⟨(0,2), (1,0), (0,0)⟩,
   ⟨(0,2), (1,1), (0,1)⟩,
   ⟨(0,2), (2,0), (0,0)⟩,
   ⟨(0,2), (2,1), (0,0)⟩,
   ⟨(0,2), (2,2), (0,0)⟩,
   ⟨(0,2), (2,3), (0,1)⟩,
   ⟨(1,0), (1,2), (0,0)⟩,
   ⟨(1,0), (2,2), (0,0)⟩,
   ⟨(1,1), (2,0), (1,0)⟩,
   ⟨(1,2), (2,0), (0,0)⟩,
   ⟨(1,2), (2,1), (1,1)⟩,
   ⟨(2,0), (2,2), (0,0)⟩,
   ⟨(2,0), (3,2), (1,0)⟩]

/-- For each row, covering the third point necessarily covers one of the
first two. Arbitrary board size and all four orientations are admitted. -/
theorem blocks (x : Obstruction) (hx : x ∈ obstructions) :
    ∀ i j a b : Nat, a ≤ 1 → b ≤ 1 → Hits i j a b x.blocked →
      Hits i j a b x.first ∨ Hits i j a b x.second := by
  simp only [obstructions, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro i j a b ha hb covered
    simp [Hits] at covered ⊢
    omega

end PentominoCornerPairs

#print axioms PentominoCornerPairs.blocks
