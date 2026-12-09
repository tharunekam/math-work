import Init.Data.List.Sort.Lemmas

namespace E19KernelSort

def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

def sort : List Nat → List Nat
  | [] => []
  | x :: xs => insert x (sort xs)

theorem insert_perm (x : Nat) (xs : List Nat) : (insert x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    simp only [insert]
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap x y ys)

theorem insert_sorted (x : Nat) {xs : List Nat} (h : xs.Pairwise (· ≤ ·)) :
    (insert x xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [insert]
  | cons y ys ih =>
    obtain ⟨least,tail⟩ := List.pairwise_cons.mp h
    simp only [insert]
    split
    · rename_i xy
      apply List.pairwise_cons.mpr
      exact ⟨fun v hv => (List.mem_cons.mp hv).elim (fun e => e ▸ xy) (fun r => Nat.le_trans xy (least v r)),h⟩
    · rename_i later
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih tail⟩
      intro v hv
      have vt := (insert_perm x ys).mem_iff.mp hv
      rcases List.mem_cons.mp vt with eq | member
      · subst v
        omega
      · exact least _ member

theorem sort_perm (xs : List Nat) : (sort xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (insert_perm x (sort xs)).trans (ih.cons x)

theorem sort_sorted (xs : List Nat) : (sort xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact insert_sorted x ih

theorem sort_eq (xs : List Nat) : sort xs = xs.mergeSort (· ≤ ·) := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
    (fun _ _ _ _ => Nat.le_antisymm) (sort_sorted xs) ?_
    ((sort_perm xs).trans (List.mergeSort_perm xs _).symm)
  simpa only [decide_eq_true_eq] using List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
    (fun a b c h k => by simp only [decide_eq_true_eq] at h k ⊢; exact Nat.le_trans h k)
    (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact Nat.le_total a b) xs

end E19KernelSort
#print axioms E19KernelSort.sort_eq
