module
prelude
public import Init.Classical
public import FiniteIndexedDeadline

@[expose] public section
namespace Erdos41.FiniteIndexedDeadline

/-- Locate an actual member of a finite indexed family inside the violating
one-based window. The labels need only be injective. -/
theorem locate (lo top : Nat) (bound : Nat → Nat)
    (violation : ∀a : Nat → Nat,
      (∀i j,lo<i → i≤top → lo<j → j≤top → a i=a j → i=j) →
      ListTripleBridge.Unique (fun x => ∃i,lo<i ∧ i≤top ∧ a i=x) →
      ∃i,lo<i ∧ i≤top ∧ bound i<a i)
    (values : Fin top → Nat) (injective : ∀i j,values i=values j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,values i=x)) :
    ∃i : Fin top, lo<i.val+1 ∧ bound (i.val+1)<values i := by
  let v (i : Nat) := if h : i-1<top then values ⟨i-1,h⟩ else 0
  have lift (i : Fin top) : v (i.val+1)=values i := by
    simp [v,i.isLt]
  let cutoff (i : Nat) := if lo<i then bound i else v i
  apply Classical.byContradiction
  intro none
  apply excludes lo top cutoff ?_ values injective unique ?_
  · intro a inj uniq
    obtain ⟨i,loi,topi,over⟩ := violation a inj uniq
    exact ⟨i,loi,topi,by simpa only [cutoff,if_pos loi] using over⟩
  · intro i
    rcases Nat.lt_or_ge lo (i.val+1) with hi | hi
    · simp only [cutoff,if_pos hi]
      have no : ¬ bound (i.val+1)<values i := fun h => none ⟨i,hi,h⟩
      omega
    · exact Nat.le_of_eq (by simp [cutoff,Nat.not_lt_of_ge hi,lift])

end Erdos41.FiniteIndexedDeadline
#print axioms Erdos41.FiniteIndexedDeadline.locate
