import Init.Data.List.Nat.Perm
import Init.Data.List.Perm
import Init.Omega
import Init.ByCases

namespace OMA.TspRecovery

/-- The label buffer after swapping the selected slot with the last valid slot. -/
def swapSlots (U : List Nat) (i : Nat) : List Nat :=
  let last := U.length - 1
  (U.set i (U[last]?.getD 0)).set last (U[i]?.getD 0)

/-- The new active buffer, after the selected slot is filled and the size decreases. -/
def swapErase (U : List Nat) (i : Nat) : List Nat := (swapSlots U i).dropLast

@[simp] theorem swapSlots_length (U : List Nat) (i : Nat) : (swapSlots U i).length = U.length := by
  simp [swapSlots]

@[simp] theorem swapErase_length (U : List Nat) (i : Nat) :
    (swapErase U i).length = U.length - 1 := by simp [swapErase]

theorem swapSlots_perm {U : List Nat} {i : Nat} (hi : i < U.length) :
    (swapSlots U i).Perm U := by
  have last : U.length - 1 < U.length := by omega
  simpa only [swapSlots, List.getElem?_eq_getElem last, List.getElem?_eq_getElem hi,
    Option.getD_some] using List.set_set_perm hi last

theorem swapSlots_last {U : List Nat} {i : Nat} (hi : i < U.length) :
    (swapSlots U i).getLast? = some (U[i]?.getD 0) := by
  have last : U.length - 1 < (U.set i (U[U.length-1]?.getD 0)).length := by
    simp only [List.length_set]
    omega
  rw [List.getLast?_eq_getElem?, swapSlots_length]
  exact List.getElem?_set_self last

theorem swapErase_cons_perm {U : List Nat} {i : Nat} (hi : i < U.length) :
    ((U[i]?.getD 0) :: swapErase U i).Perm U := by
  obtain ⟨ys, repr⟩ := List.getLast?_eq_some_iff.mp (swapSlots_last hi)
  have hperm := swapSlots_perm hi
  rw [repr] at hperm
  rw [swapErase, repr, List.dropLast_concat]
  exact (List.perm_append_singleton _ _).symm.trans hperm

theorem swapErase_perm_tail {U s : List Nat} {i : Nat} (hi : i < U.length)
    (hs : ((U[i]?.getD 0)::s).Perm U) : s.Perm (swapErase U i) :=
  List.Perm.cons_inv (hs.trans (swapErase_cons_perm hi).symm)

theorem swapErase_nodup {U : List Nat} {i : Nat} (hi : i < U.length)
    (hn : U.Nodup) : (swapErase U i).Nodup :=
  (List.nodup_cons.mp ((swapErase_cons_perm hi).nodup_iff.mpr hn)).2

theorem swapErase_selected_not_mem {U : List Nat} {i : Nat} (hi : i < U.length)
    (hn : U.Nodup) : U[i]?.getD 0 ∉ swapErase U i :=
  (List.nodup_cons.mp ((swapErase_cons_perm hi).nodup_iff.mpr hn)).1

theorem swapErase_read (U : List Nat) (i j : Nat) (hj : j < U.length - 1) :
    (swapErase U i)[j]?.getD 0 =
      if j = i then U[U.length - 1]?.getD 0 else U[j]?.getD 0 := by
  have hne : U.length - 1 ≠ j := by omega
  have jbound : j < U.length := by omega
  simp only [swapErase, List.getElem?_dropLast, swapSlots_length, if_pos hj]
  simp only [swapSlots, List.getElem?_set_ne hne]
  by_cases eq : j = i
  · subst i
    simp [List.getElem?_set_self jbound]
  · simp [eq, List.getElem?_set_ne (Ne.symm eq)]

end OMA.TspRecovery
