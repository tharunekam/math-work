module
public import A350417MaskRefine
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
namespace A350417.Event

theorem sideMask_sum (S : Finset Nat) : sideMask S = ∑ s∈S, 2^s := by
  rw [sideMask, ← List.sum_toFinset (fun s : Nat => 2^s) (S.sort_nodup (· ≤ ·))]
  simp

theorem entries_mem {k F : Nat} {S : Finset Nat} (bounds : ∀ s∈S,0<s ∧ s≤k)
    (total : (∑ s∈S,s)=F) :
    (sideMask S, ∑ s∈S,s*64^s)∈Numeric.entries k F := by
  rw [sideMask_sum]
  induction k generalizing F S with
  | zero =>
    have empty : S=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s h
      have := bounds s h
      omega
    subst S
    simp at total
    subst F
    simp [Numeric.entries]
  | succ k ih =>
    by_cases mem : k+1∈S
    · have he := Finset.sum_erase_add S (fun s => s) mem
      have hk : k+1≤F := by omega
      have subTotal : (∑ s∈S.erase (k+1),s)=F-(k+1) := by omega
      have subBounds (s : Nat) (hs : s∈S.erase (k+1)) : 0<s ∧ s≤k := by
        obtain ⟨diff,hm⟩ := Finset.mem_erase.mp hs
        have := bounds s hm
        omega
      rw [Numeric.entries, if_pos hk]
      apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨_,ih subBounds subTotal, ?_⟩
      exact Prod.ext (Finset.sum_erase_add S (fun s : Nat => 2^s) mem)
        (Finset.sum_erase_add S (fun s : Nat => s*64^s) mem)
    · apply List.mem_append_left
      apply ih _ total
      intro s hs
      have b := bounds s hs
      have : s ≠ k+1 := by rintro rfl; exact mem hs
      omega

theorem entries_complete {n : Nat} :
    atlasCovers n (fun S => ∑ s∈S,s*64^s)
      (fun F => Numeric.entries (min (n-1) F) F) := by
  intro F S bounds total
  apply entries_mem _ total
  intro s hs
  have b := bounds s hs
  have h := Finset.sum_erase_add S (fun x => x) hs
  exact ⟨b.1, le_min (by omega) (by omega)⟩

#print axioms entries_complete
end A350417.Event
