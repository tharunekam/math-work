import Init

namespace MathFleet.W104.FixedPoints

def orderedPairs (n : Nat) : Nat := n*(n-1)

theorem small_pair_bound {n : Nat} (h : n≤2) : orderedPairs n≤n := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | k+3 => omega

theorem sum_pair_bound (xs : List Nat) (h : ∀ n∈xs, n≤2) :
    (xs.map orderedPairs).sum≤xs.sum := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx := small_pair_bound (h x (by simp))
    have ht := ih (fun n hn => h n (List.mem_cons_of_mem x hn))
    simp only [List.map_cons,List.sum_cons]
    omega

theorem strict_sum_bound (xs : List Nat) (h : ∀ n∈xs, n≤2) (one : 1∈xs) :
    (xs.map orderedPairs).sum<xs.sum := by
  induction xs with
  | nil => simp at one
  | cons x xs ih =>
    have hx := small_pair_bound (h x (by simp))
    have ht : ∀ n∈xs, n≤2 := fun n hn => h n (List.mem_cons_of_mem x hn)
    rcases List.mem_cons.mp one with he | hin
    · subst x
      have b := sum_pair_bound xs ht
      simp only [List.map_cons,List.sum_cons]
      have e : orderedPairs 1=0 := rfl
      omega
    · have b := ih ht hin
      simp only [List.map_cons,List.sum_cons]
      omega

/-- The fixed-point and ordered-pair sums on a Frobenius coset force a triple
when even one element has precisely one fixed tag. -/
theorem singleton_forces_three (xs : List Nat)
    (averages : xs.sum≤(xs.map orderedPairs).sum) (one : 1∈xs) :
    ∃ n∈xs, 3≤n := by
  classical
  by_cases good : ∃ n∈xs, 3≤n
  · exact good
  · have small : ∀ n∈xs, n≤2 := by
      intro n hn
      by_cases large : 3≤n
      · exact False.elim (good ⟨n,hn,large⟩)
      · omega
    have stricter := strict_sum_bound xs small one
    omega

#print axioms singleton_forces_three
end MathFleet.W104.FixedPoints
