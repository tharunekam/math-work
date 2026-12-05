import CatalogueCNF

namespace Erdos142Interval90.BalancedCounter
open FourTermInterval Erdos142Interval90.CatalogueCNF

/-- Counter gates operate on disjoint pieces of a list of original positions. -/
def population (s : Nat → Bool) (xs : List Nat) : Nat := xs.countP s

def threshold (s : Nat → Bool) (xs : List Nat) (k : Nat) : Bool :=
  decide (k ≤ population s xs)

theorem append_population (s : Nat → Bool) (left right : List Nat) :
    population s (left++right) = population s left + population s right := by
  simp [population]

theorem split_clause (s : Nat → Bool) (left right : List Nat) (a b : Nat) :
    (!threshold s (left++right) (a+b+1) || threshold s left (a+1) || threshold s right (b+1)) = true := by
  simp only [threshold,append_population]
  by_cases hl : a+1 ≤ population s left
  · simp [hl]
  · by_cases hr : b+1 ≤ population s right
    · simp [hr]
    · have total : ¬a+b+1 ≤ population s left + population s right := by omega
      simp [total]

theorem merge_clause (s : Nat → Bool) (left right : List Nat) (a b : Nat) :
    (!threshold s left a || !threshold s right b || threshold s (left++right) (a+b)) = true := by
  simp only [threshold,append_population]
  by_cases hl : a ≤ population s left
  · by_cases hr : b ≤ population s right
    · have total : a+b ≤ population s left + population s right := Nat.add_le_add hl hr
      simp [total]
    · simp [hr]
  · simp [hl]

theorem range_population (s : Nat → Bool) (n : Nat) :
    population s (List.range n) = count s 0 n := by
  rw [←prefix_count]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,append_population,ih]
    simp [population,prefixCount]

#print axioms split_clause
#print axioms merge_clause
#print axioms range_population
end Erdos142Interval90.BalancedCounter
