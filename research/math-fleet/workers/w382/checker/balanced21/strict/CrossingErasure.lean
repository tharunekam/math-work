import CrossingData
import IntervalSearch

namespace Erdos142Interval90.CrossingData
open FourTermInterval

private theorem hits {s : Nat → Bool} {l r z a d : Nat} (free : Free s 90)
    (retained : ∀ i < 90, i ≠ z → on l r i = true → s i = true)
    (h : progression l r a d = true) : z ∈ sites a d := by
  simp only [progression,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨pos,_,_,last⟩,all⟩ := h
  by_cases has : z ∈ sites a d
  · exact has
  · have kept {i : Nat} (hi : i < 90) (member : i ∈ sites a d) : s i = true := by
      apply retained i hi _ (List.all_eq_true.mp all i member)
      exact fun eq => has (eq ▸ member)
    exact False.elim (free a d pos last (kept (by omega) (by simp [sites]))
      (kept (by omega) (by simp [sites])) (kept (by omega) (by simp [sites]))
      (kept last (by simp [sites])))

/-- Removing any one physical site from a certified pair leaves an occupied progression. -/
theorem exclusion {w : Record} (checked : w.valid = true) {s : Nat → Bool} (z : Nat)
    (retained : ∀ i < 90, i ≠ z → on w.left w.right i = true → s i = true) : ¬ Free s 90 := by
  intro free
  simp only [Record.valid,Bool.and_eq_true] at checked
  obtain ⟨⟨first,second⟩,disjoint⟩ := checked
  have p := hits free retained first
  have q := hits free retained second
  have off := List.all_eq_true.mp disjoint z p
  simp [q] at off

#print axioms exclusion
end Erdos142Interval90.CrossingData
