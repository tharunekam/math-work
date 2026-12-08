import Mathlib

/-!
The scalar line inequality used in the characteristic-three mixed-orbit count.
The local palette restrictions and the two geometric exclusions are explicit
hypotheses. This file does not assert a geometric classification.
-/
namespace Erdos132.TernaryLineCount

/-- Lower bound for the number of cross distances between ordered nonempty sizes. -/
def crossCost : Nat → Nat → Nat
  | 0, _ => 0
  | 1, j => j
  | 2, 2 => 3
  | 2, 3 => 3
  | 2, 4 => 5
  | 3, 3 => 3
  | 3, 4 => 6
  | 4, 4 => 7
  | _, _ => 9

def shortCap : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 5
  | _ => 0

def weight : Nat → Nat
  | 1 => 1
  | 2 => 1
  | 3 => 6
  | 4 => 10
  | 5 => 2
  | _ => 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem line_bound :
    ∀ (h a b c : Fin 5),
      let k := h.val + 1
      let x := a.val
      let y := b.val
      let z := c.val
      x ≤ y → y ≤ z →
      crossCost x y ≤ k → crossCost x z ≤ k → crossCost y z ≤ k →
      ¬ (x = 3 ∧ y = 3 ∧ z = 3) →
      ¬ (k = 3 ∧ 0 < x ∧ y = 3 ∧ z = 3) →
      2 * (x*y + x*z + y*z) + weight k * (shortCap x + shortCap y + shortCap z)
        ≤ (k + weight k) * (x+y+z) := by
  decide

#print axioms line_bound

/-- Combine the incidence sum with strict abundance of the k external hues.
Here `E` counts cross pairs, `M` counts short pairs, and `n` counts sites. -/
theorem short_cap_of_line_sum (E M k w n : Nat)
    (hw : 0 < w) (hE : k*n ≤ E)
    (hline : 2*E + w*(2*M) ≤ (k+w)*(2*n)) : M ≤ n := by
  by_contra! hn
  have hwM := Nat.mul_lt_mul_of_pos_left hn hw
  nlinarith

#print axioms short_cap_of_line_sum
end Erdos132.TernaryLineCount
