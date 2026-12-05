module
prelude
public import Init.Omega
public import Init.Data.List.Sublist
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace FibonacciCover.FibreCap

def mass : List Nat → Nat
  | [] => 0
  | x :: xs => x + mass xs

def excess (b : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (x - b) + excess b xs

private theorem bound_by_own_excess (b : Nat) (xs : List Nat) :
    mass xs ≤ b * xs.length + excess b xs := by
  induction xs with
  | nil => simp [mass, excess]
  | cons x xs ih =>
    simp only [mass, excess, List.length_cons, Nat.mul_succ]
    omega

private theorem excess_mono (b : Nat) {xs ys : List Nat} (h : xs.Sublist ys) :
    excess b xs ≤ excess b ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [excess]; omega
  | cons_cons _ _ ih => simp only [excess]; omega

/-- For a chosen subsequence of an exceptional-prime capacity table and any
remaining ordinary slots with capacity at most b, a universal integer dual
bounds the complete possible coverage. -/
theorem covered_mass_le_dual (b ordinary : Nat) {selected catalogue : List Nat}
    (h : selected.Sublist catalogue) :
    mass selected + b * ordinary ≤ b * (selected.length + ordinary) + excess b catalogue := by
  have own := bound_by_own_excess b selected
  have part := excess_mono b h
  rw [Nat.mul_add]
  omega

/-- With a strict dual deficit at k slots, complete coverage needs more than k. -/
theorem more_slots_of_dual_deficit (b ordinary k grid : Nat) {selected catalogue : List Nat}
    (h : selected.Sublist catalogue) (covers : grid ≤ mass selected + b * ordinary)
    (deficit : b * k + excess b catalogue < grid) :
    k < selected.length + ordinary := by
  have dual := covered_mass_le_dual b ordinary h
  apply Nat.lt_of_not_ge
  intro short
  have mono := Nat.mul_le_mul_left b short
  omega

#print axioms covered_mass_le_dual
#print axioms more_slots_of_dual_deficit
end FibonacciCover.FibreCap
