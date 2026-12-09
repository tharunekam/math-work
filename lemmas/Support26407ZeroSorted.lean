prelude
import Support26407PackingOptimality

namespace Support26407ZeroSorted
open Support26407PackingLedger

/-- Insert a number into a nondecreasing list, comparing at its head. -/
def insert (p : Nat) : List Nat → List Nat
  | [] => [p]
  | x::xs => if p ≤ x then p::x::xs else x::insert p xs

def sort : List Nat → List Nat
  | [] => []
  | x::xs => insert x (sort xs)

private theorem insert_perm (p : Nat) (xs : List Nat) : (insert p xs).Perm (p::xs) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    by_cases h : p≤x
    · simpa only [insert,if_pos h] using List.Perm.refl (p::x::xs)
    · simp only [insert,if_neg h]
      exact (ih.cons x).trans (.swap _ _ _)

private theorem insert_sorted (p : Nat) (xs : List Nat) (h : xs.Pairwise (·≤·)) :
    (insert p xs).Pairwise (·≤·) := by
  induction xs with
  | nil => simp [insert]
  | cons x xs ih =>
    obtain ⟨lower,ordered⟩ := List.pairwise_cons.mp h
    by_cases le : p≤x
    · simp only [insert,if_pos le]
      apply List.pairwise_cons.mpr
      refine ⟨?_,h⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | ht
      · exact le
      · exact Nat.le_trans le (lower y ht)
    · simp only [insert,if_neg le]
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih ordered⟩
      intro y hy
      rcases List.mem_cons.mp ((insert_perm p xs).mem_iff.mp hy) with rfl | ht
      · omega
      · exact lower y ht

private theorem sort_perm (xs : List Nat) : (sort xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (insert_perm x (sort xs)).trans (ih.cons x)

private theorem sorted (xs : List Nat) : (sort xs).Pairwise (·≤·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact insert_sorted x (sort xs) ih

theorem sort_agrees (xs : List Nat) :
    xs.mergeSort (fun x y => decide (x≤y)) = sort xs := by
  have order := List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
    (fun _ _ _ h h' => decide_eq_true (Nat.le_trans (of_decide_eq_true h) (of_decide_eq_true h')))
    (fun x y => Bool.or_eq_true_iff.mpr ((Nat.le_total x y).imp decide_eq_true decide_eq_true)) xs
  apply List.Perm.eq_of_pairwise (le := fun x y : Nat => x≤y)
    (fun _ _ _ _ h h' => Nat.le_antisymm h h') _ (sorted xs)
    ((List.mergeSort_perm xs _).trans (sort_perm xs).symm)
  simpa only [decide_eq_true_eq] using order

/-- The same ascending unused anchors, computed by structural recursion for
small finite certificates checked by kernel reduction. -/
def fastAnchors (K : List Nat) : List Nat :=
  sort (K.filter (fun q => decide (q ≠ 5) && K.all (fun p => decide ((p+1)%q ≠ 0))))

theorem agree (K : List Nat) : unusedAnchors K = fastAnchors K :=
  sort_agrees _

#print axioms agree
end Support26407ZeroSorted
