module
prelude
public import Init.Classical
public import Init.Omega
public import Init.RCases
public import Init.Data.List.Perm
public import Init.Data.List.OfFn
public import Init.Data.List.Nat.Pairwise

@[expose] public section
namespace Erdos41.DigitProjectionRecovery

/-- Equality in any two different projected coordinates identifies the point. -/
def Separating {α β : Type} {h : Nat} (f : Fin (h+1) → α → β) : Prop :=
  ∀ (i j : Fin (h+1)), i≠j → ∀ x y, f i x=f i y → f j x=f j y → x=y

private theorem find_head {α β : Type} [DecidableEq α] {h : Nat}
    (f : Fin (h+1) → α → β) (sep : Separating f) (x : α) (v : List α)
    (short : v.length≤h) (all : ∀ i, f i x∈v.map (f i)) : x∈v := by
  by_cases hx : x∈v
  · exact hx
  · let w (i : Fin (h+1)) := (List.mem_map.mp (all i)).choose
    have old (i : Fin (h+1)) : w i∈v := (List.mem_map.mp (all i)).choose_spec.1
    have measured (i : Fin (h+1)) : f i (w i)=f i x :=
      (List.mem_map.mp (all i)).choose_spec.2
    have injective (i j : Fin (h+1)) (e : w i=w j) : i=j := by
      by_cases ij : i=j
      · exact ij
      · have same := sep i j ij x (w i) (measured i).symm (by rw [e]; exact (measured j).symm)
        exact False.elim (hx (same.symm ▸ old i))
    have distinct : (List.ofFn w).Nodup := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt e
      simp only [List.getElem_ofFn] at e
      have val := congrArg Fin.val (injective _ _ e)
      exact (Nat.ne_of_lt lt) val
    have subset : List.ofFn w ⊆ v := by
      intro z hz
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      exact old i
    have cap := distinct.length_le_of_subset subset
    rw [List.length_ofFn] at cap
    omega

/-- The unordered projected lists recover the entire small unordered input,
including multiplicities. No directions need to be ordered or oriented. -/
theorem recover {α β : Type} [DecidableEq α] {h : Nat} (f : Fin (h+1) → α → β)
    (sep : Separating f) {u v : List α} (short : u.length≤h)
    (data : ∀ i,(u.map (f i)).Perm (v.map (f i))) : u.Perm v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact .nil
    | cons y t =>
      have len := (data 0).length_eq
      simp at len
  | cons x u ih =>
    have sameLength : (x::u).length=v.length := by
      simpa only [List.length_map] using (data 0).length_eq
    have hx := find_head f sep x v (sameLength ▸ short) (fun i =>
      (data i).mem_iff.mp (show f i x∈(x::u).map (f i) from .head _))
    have back := List.perm_cons_erase hx
    have rest (i : Fin (h+1)) : (u.map (f i)).Perm ((v.erase x).map (f i)) :=
      ((data i).trans (back.map (f i))).cons_inv
    have smaller : u.length≤h := by simp only [List.length_cons] at short; omega
    exact ((ih (v:=v.erase x) smaller rest).cons x).trans back.symm

/-- Marker positions in the base-256 context-free construction with the fixed
offsets 3,2,1,0 removed. -/
def digitForm (i : Fin 4) (x : Nat × Nat) : Nat :=
  match i.val with
  | 0 => 3*x.1+2*x.2
  | 1 => x.1+2*x.2
  | 2 => x.1+x.2
  | _ => x.1

theorem digit_separating : Separating (h:=3) digitForm := by
  intro i j ij x y e1 e2
  have ne : i.val≠j.val := fun eq => ij (Fin.ext eq)
  have bi := i.isLt
  have bj := j.isLt
  have hi : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  have hj : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
  rcases hi with hi|hi|hi|hi <;> rcases hj with hj|hj|hj|hj <;>
    simp only [digitForm,hi] at e1 <;> simp only [digitForm,hj] at e2 <;>
    apply Prod.ext <;> omega

theorem parameters {u v : List (Nat × Nat)} (short : u.length≤3)
    (data : ∀ i,(u.map (digitForm i)).Perm (v.map (digitForm i))) : u.Perm v :=
  recover (h:=3) digitForm digit_separating short data

end Erdos41.DigitProjectionRecovery
#print axioms Erdos41.DigitProjectionRecovery.recover
#print axioms Erdos41.DigitProjectionRecovery.digit_separating
#print axioms Erdos41.DigitProjectionRecovery.parameters
