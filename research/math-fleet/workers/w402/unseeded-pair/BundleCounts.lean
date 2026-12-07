import BundleInvariant

namespace W402.GrowthProgram

theorem count_mono_flags (before after : Nat → Bool) (size : Nat)
    (positive : ∀ j, j < size → before j = true → after j = true) :
    count before size ≤ count after size := by
  induction size with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have lower := ih (fun j hj => positive j (by omega))
    have atLast := positive n (by omega)
    cases hb : before n <;> cases ha : after n <;>
      simp_all [count] <;> omega

theorem count_mono_size (flag : Nat → Bool) {before after : Nat} (bound : before ≤ after) :
    count flag before ≤ count flag after := by
  obtain ⟨more,rfl⟩ := Nat.exists_eq_add_of_le bound
  induction more with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    change count flag before ≤ count flag (before+n) + (if flag (before+n) then 1 else 0)
    omega

theorem Extends.count_le {before after : Board} (extends : Extends before after)
    (small : after.size ≤ 21) {pivot : Nat} (inside : pivot < 22) :
    count (adjacent before pivot) before.size ≤ count (adjacent after pivot) after.size := by
  have prior := extends.1
  exact (count_mono_flags _ _ before.size
    (fun j hj edge => extends.2 pivot j inside (by omega) edge)).trans
    (count_mono_size _ prior)

def FullMarks (board : Board) : Prop :=
  ∀ j, j < 2 → 2 ≤ count (adjacent board j) board.size

theorem Extends.fullMarks {before after : Board} (extends : Extends before after)
    (small : after.size ≤ 21) (full : FullMarks before) : FullMarks after := by
  intro j marked
  exact (full j marked).trans (extends.count_le small (by omega))

end W402.GrowthProgram
#print axioms W402.GrowthProgram.count_mono_flags
#print axioms W402.GrowthProgram.count_mono_size
#print axioms W402.GrowthProgram.Extends.count_le
#print axioms W402.GrowthProgram.Extends.fullMarks
