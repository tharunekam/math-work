module

prelude
public import RootedCubicBridge

@[expose] public section

namespace Erdos41.FrontierPositions

/-- The indexed upper bound recorded by a deadline continuation. -/
theorem bounds (deadline : Nat → Nat) (depth : Nat) (r xs : List Nat)
    (h : RootedFrontier.Follows deadline depth r xs) :
    ∀ i, i<xs.length → (xs[i]?.getD 0)≤deadline (depth+i+1) := by
  induction xs generalizing depth r with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨above,cap,tail⟩ := h
    intro i hi
    cases i with
    | zero => simpa using cap
    | succ i =>
      have b := ih (depth+1) (x::r) tail i (by simpa using hi)
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using b

/-- When the old prefix is increasing in forward order, the full row is
increasing and the deadline and index descriptions agree. -/
theorem follows_iff (deadline : Nat → Nat) (depth : Nat) (r xs : List Nat)
    (old : r.reverse.Pairwise (· < ·)) :
    RootedFrontier.Follows deadline depth r xs ↔
      (r.reverse++xs).Pairwise (· < ·) ∧
      ∀ i, i<xs.length → (xs[i]?.getD 0)≤deadline (depth+i+1) := by
  constructor
  · intro h
    refine ⟨?_,bounds deadline depth r xs h⟩
    induction xs generalizing depth r with
    | nil => simpa using old
    | cons x xs ih =>
      obtain ⟨above,cap,tail⟩ := h
      have next : (x::r).reverse.Pairwise (· < ·) := by
        rw [List.reverse_cons]
        apply List.pairwise_append.mpr
        refine ⟨old,by simp,?_⟩
        intro a ha b hb
        have q : b=x := by simpa using hb
        exact q.symm ▸ above a (by simpa using ha)
      simpa [List.reverse_cons,List.append_assoc] using ih (depth+1) (x::r) next tail
  · rintro ⟨ordered,upper⟩
    exact RootedCubicBridge.follows_of_bounds deadline depth r xs ordered upper

end Erdos41.FrontierPositions
#print axioms Erdos41.FrontierPositions.follows_iff
