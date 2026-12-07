import FieldExceptionalSignature
import Mathlib.Algebra.BigOperators.Fin

namespace Erdos132.FieldTables.Exceptional.Signature
open scoped BigOperators

private theorem total_perm {n : Nat} (π : Equiv.Perm (Fin n)) (f : Fin n→Nat) :
    total (fun i => f (π i))=total f := by
  simp only [total,Fin.sum_ofFn]
  exact π.sum_comp f

private theorem mark_perm {n : Nat} {g h : Graph n} (π : Equiv.Perm (Fin n))
    (rel : ∀ i j,i≠j → g i j=h (π i) (π j)) (i : Fin n) : mark g i=mark h (π i) := by
  unfold mark
  rw [←total_perm π (fun v => if π i=v then 0 else 8^(h (π i) v))]
  apply congrArg total
  funext j
  by_cases ij : i=j
  · subst j
    simp
  · simp only [if_neg ij,if_neg (fun e => ij (π.injective e)),rel i j ij]

private theorem cached {n : Nat} (g : Graph n) (i : Fin n) :
    (List.ofFn (mark g)).toArray[i.val]?.getD 0=mark g i := by simp

/-- Both finite sums are invariant under every permutation of the sites.
No hypothesis is made on the unused diagonal of either distance matrix. -/
theorem score_perm {n : Nat} {g h : Graph n} (π : Equiv.Perm (Fin n))
    (rel : ∀ i j,i≠j → g i j=h (π i) (π j)) : score g=score h := by
  have marks := mark_perm π rel
  have first : total (fun i : Fin n => (mark g i)^3)=total (fun i : Fin n => (mark h i)^3) := by
    rw [←total_perm π (fun i : Fin n => (mark h i)^3)]
    exact congrArg total (funext fun i => congrArg (fun t : Nat => t^3) (marks i))
  have second :
      total (fun i : Fin n => total (fun j : Fin n =>
        if i=j then 0 else edgeValue (mark g i) (mark g j) (g i j))) =
      total (fun i : Fin n => total (fun j : Fin n =>
        if i=j then 0 else edgeValue (mark h i) (mark h j) (h i j))) := by
    rw [←total_perm π (fun i : Fin n => total (fun j : Fin n =>
        if i=j then 0 else edgeValue (mark h i) (mark h j) (h i j)))]
    apply congrArg total
    funext i
    rw [←total_perm π (fun j : Fin n =>
        if π i=j then 0 else edgeValue (mark h (π i)) (mark h j) (h (π i) j))]
    apply congrArg total
    funext j
    by_cases eq : i=j
    · subst j
      simp
    · simp only [if_neg eq,if_neg (fun e => eq (π.injective e)),marks,rel i j eq]
  simp only [score,cached,first,second]

end Erdos132.FieldTables.Exceptional.Signature
#print axioms Erdos132.FieldTables.Exceptional.Signature.score_perm
