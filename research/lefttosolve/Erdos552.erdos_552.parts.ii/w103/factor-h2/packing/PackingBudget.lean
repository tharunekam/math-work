import Init.Omega

namespace Ramsey552.PackingBudget

/-- After deleting i spanning one-factors, the remaining guaranteed degree
is d-i and the order deficit has increased from c to c+i. -/
def permits (c d j : Nat) : Prop := ∀ i < j, 45 * (c+i) + 240 < d-i

/-- The exact number of rounds certified by this degree threshold. -/
def capacity (c d : Nat) : Nat := (d+45-45*c-240)/46

theorem iff_capacity (c d j : Nat) : permits c d j ↔ j ≤ capacity c d := by
  unfold permits capacity
  constructor
  · intro h
    cases j with
    | zero => omega
    | succ j => have := h j (Nat.lt_succ_self j); omega
  · intro h i hi
    omega

theorem step {c d j : Nat} (h : permits c d (j+1)) :
    45*c+240<d ∧ permits (c+1) (d-1) j := by
  have first := h 0 (Nat.zero_lt_succ _)
  constructor
  · simpa using first
  · intro i hi
    have next := h (i+1) (by omega)
    omega

theorem maximal (c d : Nat) : permits c d (capacity c d) ∧ ¬permits c d (capacity c d+1) := by
  rw [iff_capacity,iff_capacity]
  omega

#print axioms iff_capacity
#print axioms step
#print axioms maximal
end Ramsey552.PackingBudget
