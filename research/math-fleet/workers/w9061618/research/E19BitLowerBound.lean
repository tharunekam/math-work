module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.List.Lemmas
public import Init.Data.List.Range
public import Init.Data.List.Nat.Range
public import Init.Omega

public section
namespace E19BitLowerBound

def mass (slots : List Nat) : Nat := (slots.map fun i => 2^i).sum

/-- The r least available bit positions minimize the contribution of r
remaining incidences. The cleared form avoids natural subtraction. -/
theorem lowest_slots (slots : List Nat) (first : Nat)
    (sorted : slots.Pairwise (· < ·)) (above : ∀ d ∈ slots, first ≤ d) :
    2^(first + slots.length) ≤ mass slots + 2^first := by
  induction slots generalizing first with
  | nil => simp [mass]
  | cons x xs ih =>
    have pair := List.pairwise_cons.mp sorted
    have large := above x List.mem_cons_self
    have after : ∀ y ∈ xs, first+1 ≤ y := by
      intro y hy
      have h := pair.1 y hy
      omega
    have rest := ih (first+1) pair.2 after
    have single := Nat.pow_le_pow_right (by decide : 0 < 2) large
    rw [Nat.pow_succ,Nat.mul_two] at rest
    change 2^(first+(xs.length+1)) ≤ (2^x+mass xs)+2^first
    rw [show first+(xs.length+1)=(first+1)+xs.length by omega]
    omega

theorem consecutive (first n : Nat) :
    mass ((List.range n).map (fun j => first+j)) + 2^first = 2^(first+n) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    simp only [mass,List.range_succ,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero] at ih ⊢
    rw [show first+(n+1)=(first+n)+1 by omega,Nat.pow_succ,Nat.mul_two]
    omega

end E19BitLowerBound
#print axioms E19BitLowerBound.lowest_slots
#print axioms E19BitLowerBound.consecutive
