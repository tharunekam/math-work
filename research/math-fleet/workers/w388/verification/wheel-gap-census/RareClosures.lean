prelude
import Init.Omega
import Init.Data.List.Count
import Init.Data.List.Nat.Sum
import Init.Data.Nat.Lemmas

namespace WheelGapFrequency

def markedCount (q : Nat) (gaps : List Nat) : Nat :=
  gaps.countP fun g => decide (q ∣ g)

theorem minimum_marked_width {width q : Nat} (positive : 0 < width)
    (evenWidth : width % 2 = 0) (oddPrime : q % 2 = 1) (divides : q ∣ width) :
    q*2 ≤ width := by
  obtain ⟨n, rfl⟩ := divides
  apply Nat.mul_le_mul_left
  have nonzero : n ≠ 0 := by
    intro hn
    simp [hn] at positive
  have notOne : n ≠ 1 := by
    intro hn
    simp [hn] at evenWidth
    omega
  omega

/-- A bound on the total number of divisible old gaps in any even wheel. -/
theorem total_marked_width (q : Nat) (gaps : List Nat) (oddPrime : q % 2 = 1)
    (positiveEven : ∀ g ∈ gaps, 0 < g ∧ g % 2 = 0) :
    (q*2) * markedCount q gaps ≤ gaps.sum := by
  induction gaps with
  | nil => simp [markedCount]
  | cons g gs ih =>
    have this := positiveEven g (by simp)
    have tail := ih (fun x hx => positiveEven x (by simp [hx]))
    by_cases mark : q ∣ g
    · have width := minimum_marked_width this.1 this.2 oddPrime mark
      simp [markedCount, mark, Nat.mul_add] at *
      omega
    · simp [markedCount, mark] at *
      omega

def multipleJoins (deletedCounts : List Nat) : Nat :=
  deletedCounts.countP fun d => decide (2 ≤ d)

/-- Every join uses one deletion; each multi-deletion join uses at least one more. -/
theorem multi_join_excess (deletedCounts : List Nat)
    (positive : ∀ d ∈ deletedCounts, 0 < d) :
    multipleJoins deletedCounts + deletedCounts.length ≤ deletedCounts.sum := by
  induction deletedCounts with
  | nil => simp [multipleJoins]
  | cons d ds ih =>
    have hd := positive d (by simp)
    have tail := ih (fun x hx => positive x (by simp [hx]))
    simp only [multipleJoins] at tail
    by_cases multiple : 2 ≤ d <;>
      simp [multipleJoins, multiple] <;> omega

/-- One step in the elementary odd-factor product estimate. -/
private theorem odd_endpoint_product (k : Nat) :
    (k+2)*k ≤ (k+1)*(k+1) := by
  simp [Nat.mul_add, Nat.mul_comm]
  omega

/-- Track a subset of the odd factors 3,5,...,2n+1. The first component multiplies
the selected odd factors; the second multiplies each selected factor minus one. -/
def oddProducts (selected : Nat → Bool) : Nat → Nat × Nat
  | 0 => (1,1)
  | n+1 =>
    let p := oddProducts selected n
    if selected n then ((2*n+3)*p.1, (2*n+2)*p.2) else p

private theorem product_step {A B k : Nat} (previous : A*A ≤ k*(B*B)) :
    ((k+2)*A)*((k+2)*A) ≤ (k+2)*(((k+1)*B)*((k+1)*B)) := by
  have one := Nat.mul_le_mul_left ((k+2)*(k+2)) previous
  have two := Nat.mul_le_mul_left (k+2) (Nat.mul_le_mul_right (B*B) (odd_endpoint_product k))
  calc
    ((k+2)*A)*((k+2)*A) = ((k+2)*(k+2))*(A*A) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ ((k+2)*(k+2))*(k*(B*B)) := one
    _ = (k+2)*(((k+2)*k)*(B*B)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ (k+2)*(((k+1)*(k+1))*(B*B)) := two
    _ = (k+2)*(((k+1)*B)*((k+1)*B)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem odd_products_square_bound (selected : Nat → Bool) (n : Nat) :
    (oddProducts selected n).1 * (oddProducts selected n).1 ≤
      (2*n+1)*((oddProducts selected n).2*(oddProducts selected n).2) := by
  induction n with
  | zero => simp [oddProducts]
  | succ n ih =>
    cases h : selected n with
    | false =>
      simp only [oddProducts, h, Bool.false_eq_true, if_false]
      exact Nat.le_trans ih (Nat.mul_le_mul_right _ (by omega))
    | true =>
      simp only [oddProducts, h, if_true]
      simpa only [Nat.mul_succ, Nat.add_assoc] using product_step ih

/-- If the old gaps have the squarefree wheel's period and population, and the exact
join census holds, square the frequency estimate to express it entirely in naturals. -/
theorem multi_join_frequency_square (q n : Nat) (selected : Nat → Bool)
    (gaps deletedCounts : List Nat) (nextOdd : q = 2*n+3)
    (positiveEven : ∀ g ∈ gaps, 0 < g ∧ g % 2 = 0)
    (positive : ∀ d ∈ deletedCounts, 0 < d)
    (period : gaps.sum = 2*(oddProducts selected n).1)
    (population : gaps.length = (oddProducts selected n).2)
    (totalDeleted : deletedCounts.sum = gaps.length)
    (joinCensus : deletedCounts.length + markedCount q gaps = gaps.length) :
    (q*multipleJoins deletedCounts)*(q*multipleJoins deletedCounts) ≤
      (q-2)*(gaps.length*gaps.length) := by
  have oddQ : q%2 = 1 := by omega
  have excess := multi_join_excess deletedCounts positive
  have collisions : multipleJoins deletedCounts ≤ markedCount q gaps := by omega
  have width := total_marked_width q gaps oddQ positiveEven
  rw [period] at width
  have all := Nat.le_trans (Nat.mul_le_mul_left (q*2) collisions) width
  have doubled : 2*(q*multipleJoins deletedCounts) ≤ 2*(oddProducts selected n).1 := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using all
  have scale : q*multipleJoins deletedCounts ≤ (oddProducts selected n).1 := by omega
  have ratios := odd_products_square_bound selected n
  rw [← population] at ratios
  have factor : q-2 = 2*n+1 := by omega
  rw [factor]
  exact Nat.le_trans (Nat.mul_le_mul scale scale) ratios

#print axioms multi_join_frequency_square
#print axioms minimum_marked_width
#print axioms total_marked_width
#print axioms multi_join_excess
#print axioms odd_products_square_bound

end WheelGapFrequency
