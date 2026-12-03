import Mathlib.Data.Nat.Digits.Defs

namespace TestOutput

def ZeroSplit (b x y : ℕ) : Prop :=
  ∃ left block right : List ℕ,
    Nat.digits b (x ^ 2) = left ++ block ++ right ∧ block ≠ [] ∧
    (∀ d ∈ block, d ≠ 0) ∧ (left = [] ∨ left.getLast? = some 0) ∧
    (right = [] ∨ right.head? = some 0) ∧ y = Nat.ofDigits b block

private def successors (b x : ℕ) : List ℕ :=
  ((Nat.digits b (x ^ 2)).splitOn 0).map (Nat.ofDigits b)

private theorem mem_successors {b x y : ℕ} (h : ZeroSplit b x y) : y ∈ successors b x := by
  obtain ⟨left, block, right, hd, _, hnonzero, hleft, hright, hy⟩ := h
  have hz : 0 ∉ block := fun h0 => hnonzero 0 h0 rfl
  have hsuf : block ∈ (block ++ right).splitOn 0 := by
    rcases hright with rfl | hr
    · simp [List.splitOn_eq_singleton hz]
    · obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp hr
      simp [List.splitOn_append_cons_self_of_not_mem hz]
  apply List.mem_map.mpr
  refine ⟨block, ?_, hy.symm⟩
  rw [hd, List.append_assoc]
  rcases hleft with rfl | hl
  · simpa using hsuf
  · obtain ⟨pref, rfl⟩ := List.getLast?_eq_some_iff.mp hl
    simp only [List.append_assoc, List.singleton_append, List.splitOn_append_cons_self]
    exact List.mem_append_right _ hsuf

end TestOutput
