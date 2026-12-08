prelude
import Init.Data.List.Lemmas
import Init.Data.List.Pairwise
import Init.Omega

namespace DenseSidon.Sparse
/-- Keep the last occurrence of each sum. Each extra occurrence pays a single
unit, even when the sum has a large number of representations. -/
def lastCopies : List Nat → List Nat
  | [] => []
  | x::xs => if x∈xs then lastCopies xs else x::lastCopies xs

def repeats : List Nat → Nat
  | [] => 0
  | x::xs => if x∈xs then repeats xs+1 else repeats xs

private theorem last_mem (xs : List Nat) (t : Nat) : t∈lastCopies xs ↔ t∈xs := by
  induction xs with
  | nil => simp [lastCopies]
  | cons x xs ih =>
    by_cases h : x∈xs
    · simp only [lastCopies,if_pos h,List.mem_cons,ih]
      exact ⟨Or.inr,fun e => e.elim (fun eq => eq ▸ h) id⟩
    · simp [lastCopies,h,ih]

theorem last_copies_nodup (xs : List Nat) : (lastCopies xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    by_cases h : x∈xs
    · simpa only [lastCopies,if_pos h] using ih
    · simpa only [lastCopies,if_neg h,List.nodup_cons,last_mem] using And.intro h ih

theorem representation_defect (xs : List Nat) : repeats xs + (lastCopies xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : x∈xs <;> simp [lastCopies,repeats,h] <;> omega

theorem repeats_mono (xs ys : List Nat) : repeats ys≤repeats (xs++ys) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => simp only [List.cons_append,repeats]; split <;> omega

theorem repeats_rises {xs ys : List Nat} {t : Nat} (hx : t∈xs) (hy : t∈ys) :
    repeats ys<repeats (xs++ys) := by
  induction xs with
  | nil => cases hx
  | cons x xs ih =>
    simp only [List.cons_append,repeats]
    cases List.mem_cons.mp hx with
    | inl h =>
      subst t
      have inside : x∈xs++ys := List.mem_append.mpr (Or.inr hy)
      rw [if_pos inside]
      have := repeats_mono xs ys
      omega
    | inr h => have := ih h; split <;> omega


end DenseSidon.Sparse
#print axioms DenseSidon.Sparse.last_copies_nodup
#print axioms DenseSidon.Sparse.representation_defect
#print axioms DenseSidon.Sparse.repeats_rises
