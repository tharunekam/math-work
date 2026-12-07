import BundleInvariant

namespace W402.GrowthProgram

def Bounded (board : Board) : Prop :=
  ∀ i j, i < 22 → j < 22 → adjacent board i j = true →
    i < board.size ∧ j < board.size

theorem Placement.bounded {V : Type u} {edge : V → V → Prop} {a b : V}
    {board : Board} (placement : Placement edge a b board) : Bounded board := by
  intro i j hi hj bit
  have real := placement.holds i j hi hj bit
  exact ⟨real.1, real.2.1⟩

theorem addEdge_bounded {board : Board} (bounded : Bounded board)
    {pivot target : Nat} (inside : pivot < board.size)
    (pivotBound : pivot < 22) (targetBound : target < 22) :
    Bounded (addEdge board pivot target) := by
  intro i j hi hj edge
  change i < max board.size (target + 1) ∧ j < max board.size (target + 1)
  rcases (adjacent_add board pivotBound targetBound hj).mp edge with
    old | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have prior := bounded i j hi hj old
    exact ⟨Nat.lt_of_lt_of_le prior.1 (Nat.le_max_left _ _),
      Nat.lt_of_lt_of_le prior.2 (Nat.le_max_left _ _)⟩
  · exact ⟨Nat.lt_of_lt_of_le inside (Nat.le_max_left _ _),
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)⟩
  · exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _),
      Nat.lt_of_lt_of_le inside (Nat.le_max_left _ _)⟩

def Placement.restrict {V : Type u} {edge : V → V → Prop} {a b : V}
    {before after : Board} (placement : Placement edge a b after)
    (bounded : Bounded before) (large : 2 ≤ before.size) (extension : Extends before after) :
    Placement edge a b before where
  name := placement.name
  injective := fun i j hi hj => placement.injective i j
    (Nat.lt_of_lt_of_le hi extension.1) (Nat.lt_of_lt_of_le hj extension.1)
  first := placement.first
  second := placement.second
  large := large
  small := Nat.le_trans extension.1 placement.small
  holds := by
    intro i j hi hj edge
    have limits := bounded i j hi hj edge
    have real := placement.holds i j hi hj (extension.2 i j hi hj edge)
    exact ⟨limits.1, limits.2, real.2.2⟩

end W402.GrowthProgram

#print axioms W402.GrowthProgram.addEdge_bounded
#print axioms W402.GrowthProgram.Placement.restrict
