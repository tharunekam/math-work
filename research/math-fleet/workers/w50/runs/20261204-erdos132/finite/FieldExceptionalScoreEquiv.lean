import FieldExceptionalSignature
import Mathlib.Algebra.BigOperators.Fin

namespace Erdos132.FieldTables.Exceptional.Signature

private theorem total_equiv {n : Nat} (e : Equiv.Perm (Fin n)) (f g : Fin n → Nat)
    (same : ∀ i, f i=g (e i)) : total f=total g := by
  simp only [total,Fin.sum_ofFn]
  exact Fintype.sum_equiv e f g same

private theorem cached_mark {n : Nat} (g : Graph n) (i : Fin n) :
    (((List.ofFn (mark g)).toArray)[i.val]?).getD 0=mark g i := by
  simp [List.getElem?_toArray,List.getElem?_ofFn,i.isLt]

private theorem score_formula {n : Nat} (g : Graph n) :
    score g=(total (fun i => (mark g i)^3)%modulus)*modulus+
      total (fun i => total (fun j => if i=j then 0 else
        edgeValue (mark g i) (mark g j) (g i j)))%modulus := by
  simp only [score,cached_mark]

/-- The diagonal of a colour matrix is unobserved. Both moments are
invariant under an arbitrary simultaneous permutation of row and column sites. -/
theorem score_equiv {n : Nat} (e : Equiv.Perm (Fin n)) {f g : Graph n}
    (edge : ∀ i j,i≠j → f i j=g (e i) (e j)) : score f=score g := by
  have copied (i : Fin n) : mark f i=mark g (e i) := by
    unfold mark
    apply total_equiv e
    intro j
    by_cases same : i=j
    · subst j
      simp
    · simp only [if_neg same,if_neg (e.injective.ne same),edge i j same]
  have a : total (fun i => (mark f i)^3)=total (fun i => (mark g i)^3) :=
    total_equiv e _ _ (fun i => congrArg (fun u : Nat => u^3) (copied i))
  have b : total (fun i => total (fun j => if i=j then 0 else
      edgeValue (mark f i) (mark f j) (f i j))) =
      total (fun i => total (fun j => if i=j then 0 else
      edgeValue (mark g i) (mark g j) (g i j))) := by
    apply total_equiv e
    intro i
    apply total_equiv e
    intro j
    by_cases same : i=j
    · subst j
      simp
    · simp only [if_neg same,if_neg (e.injective.ne same),copied,edge i j same]
  rw [score_formula,score_formula,a,b]

end Erdos132.FieldTables.Exceptional.Signature
#print axioms Erdos132.FieldTables.Exceptional.Signature.score_equiv
