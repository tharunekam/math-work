prelude
import RamseyUniversalityProduct
import Init.Data.Fin.Lemmas

namespace Erdos77Universality

private theorem split_count {V : Type} (p : V → Bool) (B : List V) :
    (B.filter p).length+(B.filter (fun y => !(p y))).length=B.length := by
  induction B with
  | nil => rfl
  | cons a B ih => cases h:p a <;> simp [List.filter,h] <;> omega

/-- Some predicate meets the target size when it is positive, every element
is covered, and the number of elements exceeds the total strict capacity. -/
theorem large_bucket {V : Type} (n : Nat) (p : Fin n → V → Bool) (A : List V)
    (m : Nat) (hne : 0<A.length)
    (large : n*m≤A.length) (cover : ∀ x∈A, ∃ j, p j x=true) :
    ∃ j, m≤(A.filter (p j)).length := by
  induction n generalizing A with
  | zero =>
    cases A with
    | nil => simp at hne
    | cons x _ =>
      obtain ⟨j,_⟩ := cover x (List.mem_cons_self)
      exact Fin.elim0 j
  | succ n ih =>
    by_cases h : m≤(A.filter (p 0)).length
    · exact ⟨0,h⟩
    · let B := A.filter (fun x => !(p 0 x))
      have eq : (A.filter (p 0)).length+B.length=A.length := split_count (p 0) A
      rw [Nat.succ_mul] at large
      have coverB : ∀ x∈B, ∃ j : Fin n, p j.succ x=true := by
        intro x hx
        have hf := List.mem_filter.mp hx
        obtain ⟨j,hj⟩ := cover x hf.1
        refine Fin.cases ?_ (fun j hj => ⟨j,hj⟩) j hj
        intro hz
        simp [hz] at hf
      obtain ⟨j,hj⟩ := ih (fun j => p j.succ) B (by omega) (by omega) coverB
      exact ⟨j.succ,Nat.le_trans hj ((List.Sublist.filter (p j.succ)
        (show B.Sublist A from List.filter_sublist)).length_le)⟩

end Erdos77Universality
#print axioms Erdos77Universality.large_bucket
