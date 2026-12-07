module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.Fin.Lemmas
public import Init.Omega
@[expose] public section

namespace Erdos132.AnchorStrictOrder

/-- A strictly increasing self-map of a finite ordinal fixes every entry. -/
theorem increasing_identity {n : Nat} (p : Fin n → Fin n)
    (inc : ∀ i j, i.val < j.val → (p i).val < (p j).val) (i : Fin n) : p i = i := by
  have gap (a : Fin n) (k : Nat) (bound : a.val + k < n) :
      (p a).val + k ≤ (p ⟨a.val+k,bound⟩).val := by
    induction k with
    | zero => simpa only [Nat.add_zero]
    | succ k ih =>
      have smaller : a.val + k < n := by omega
      have first := ih smaller
      have next := inc ⟨a.val+k,smaller⟩ ⟨a.val+(k+1),bound⟩ (by omega)
      omega
  have inRange := i.isLt
  let z : Fin n := ⟨0, by omega⟩
  have lo := gap z i.val (by simpa [z] using inRange)
  change (p z).val + i.val ≤ (p ⟨0+i.val,by simpa only [Nat.zero_add] using inRange⟩).val at lo
  have zi : (⟨0+i.val,by simpa only [Nat.zero_add] using inRange⟩ : Fin n) = i :=
    Fin.ext (Nat.zero_add _)
  rw [zi] at lo
  have edge : i.val + (n-1-i.val) < n := by omega
  have hi := gap i (n-1-i.val) edge
  have ceiling := (p ⟨i.val+(n-1-i.val),edge⟩).isLt
  apply Fin.ext
  omega

/-- Increasing labellings of the same finite exterior set agree pointwise.
An inclusion in one direction suffices because both have the same number of positions. -/
theorem matching {n : Nat} {V : Type} (key : V → Nat) (left right : Fin n → V)
    (increasingL : ∀ i j, i.val < j.val → key (left i) < key (left j))
    (increasingR : ∀ i j, i.val < j.val → key (right i) < key (right j))
    (covered : ∀ i, ∃ j, left i = right j) : ∀ i, left i = right i := by
  let p : Fin n → Fin n := fun i => Classical.choose (covered i)
  have hp (i : Fin n) : left i = right (p i) := Classical.choose_spec (covered i)
  have mono (i j : Fin n) (ij : i.val < j.val) : (p i).val < (p j).val := by
    have less := increasingL i j ij
    rw [hp i,hp j] at less
    if e : (p i).val = (p j).val then
      have ix := Fin.ext e
      rw [ix] at less
      exact False.elim (Nat.lt_irrefl _ less)
    else if lt : (p i).val < (p j).val then exact lt
    else
      have rev := increasingR (p j) (p i) (by omega)
      omega
  intro i
  exact (hp i).trans (congrArg right (increasing_identity p mono i))

end Erdos132.AnchorStrictOrder
#print axioms Erdos132.AnchorStrictOrder.increasing_identity
#print axioms Erdos132.AnchorStrictOrder.matching
