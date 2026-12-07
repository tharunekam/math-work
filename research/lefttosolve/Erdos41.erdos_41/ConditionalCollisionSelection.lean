module
prelude
public import Init.Omega
public import Init.Data.Nat.Lemmas
public import Init.Data.List.Basic

@[expose] public section
namespace Erdos41.ConditionalCollisionSelection

/-- Given two conditional scores, continue along a child with smaller score.
Bits are accumulated in reverse chronological order. -/
def complete (score : List Bool → Nat) : Nat → List Bool → List Bool
  | 0, bits => bits
  | k+1, bits =>
    if score (true :: bits) ≤ score (false :: bits) then
      complete score k (true :: bits)
    else complete score k (false :: bits)

/-- A weighted average of two scores bounds the smaller child.
Weights and scores use a single integer denominator. -/
theorem split {a b x y z : Nat} (pos : 0 < a+b)
    (average : a*x+b*y ≤ (a+b)*z) :
    (if x ≤ y then x else y) ≤ z := by
  cases Nat.lt_or_ge y x with
  | inl h =>
    have hn : ¬ x ≤ y := by omega
    simp only [if_neg hn]
    have bound : (a+b)*y ≤ (a+b)*z := by
      calc (a+b)*y = a*y+b*y := Nat.add_mul _ _ _
           _ ≤ a*x+b*y := Nat.add_le_add_right (Nat.mul_le_mul_left a (Nat.le_of_lt h)) _
           _ ≤ (a+b)*z := average
    exact Nat.le_of_mul_le_mul_left bound pos
  | inr h =>
    simp only [if_pos h]
    have bound : (a+b)*x ≤ (a+b)*z := by
      calc (a+b)*x = a*x+b*x := Nat.add_mul _ _ _
           _ ≤ a*x+b*y := Nat.add_le_add_left (Nat.mul_le_mul_left b h) _
           _ ≤ (a+b)*z := average
    exact Nat.le_of_mul_le_mul_left bound pos

/-- Every deterministic completion has cost bounded by the starting score,
whenever the given integer scores satisfy the conditional-average inequality. -/
theorem complete_le (score : List Bool → Nat) (a b : Nat) (pos : 0 < a+b)
    (average : ∀ bits, a*score (true :: bits) + b*score (false :: bits)
      ≤ (a+b)*score bits) (k : Nat) (bits : List Bool) :
    score (complete score k bits) ≤ score bits := by
  induction k generalizing bits with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have h := split pos (average bits)
    cases Nat.lt_or_ge (score (false :: bits)) (score (true :: bits)) with
    | inl hlt =>
      have hn : ¬ score (true :: bits) ≤ score (false :: bits) := by omega
      simp only [complete, if_neg hn]
      simp only [if_neg hn] at h
      exact Nat.le_trans (ih _) h
    | inr hle =>
      simp only [complete, if_pos hle]
      simp only [if_pos hle] at h
      exact Nat.le_trans (ih _) h

end Erdos41.ConditionalCollisionSelection

#print axioms Erdos41.ConditionalCollisionSelection.split
#print axioms Erdos41.ConditionalCollisionSelection.complete_le
