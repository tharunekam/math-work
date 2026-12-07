import Init

namespace Erdos66

/-- Number of occupied sums with representation count strictly above the cutoff. -/
def heavy (cutoff : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if cutoff < x then 1 else 0) + heavy cutoff xs

/-- A lower bound on mass forces many large representation counts. The list may
be restricted to the actual sumset, so the cost of the small counts depends
on the size of the sumset rather than on the ambient interval length. -/
theorem mass_le (xs : List Nat) (cutoff cap : Nat) (bounded : ∀ x ∈ xs, x ≤ cap) :
    xs.sum ≤ cutoff * xs.length + cap * heavy cutoff xs := by
  induction xs with
  | nil => simp [heavy]
  | cons x xs ih =>
    have hx := bounded x (by simp)
    have htail := ih (fun y hy => bounded y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons, heavy, Nat.mul_succ]
    by_cases h : cutoff < x
    · rw [if_pos h, Nat.mul_add, Nat.mul_one]
      omega
    · rw [if_neg h, Nat.zero_add]
      omega

/-- Finite threshold test used for the spikes of a thin additive basis. -/
theorem many_large_counts {xs : List Nat} {cutoff cap count : Nat}
    (bounded : ∀ x ∈ xs, x ≤ cap)
    (mass : cutoff * xs.length + cap * count < xs.sum) :
    count < heavy cutoff xs := by
  have h := mass_le xs cutoff cap bounded
  apply Nat.lt_of_not_ge
  intro hsmall
  have hmul := Nat.mul_le_mul_left cap hsmall
  omega

end Erdos66

#print axioms Erdos66.mass_le
#print axioms Erdos66.many_large_counts
