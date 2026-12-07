import Init

namespace W102.SaturatedStarCover

private theorem length_of_equal_blocks {α : Type u}
    (blocks : List (List α)) (k : Nat) (sizes : ∀ b ∈ blocks, b.length = k) :
    blocks.flatten.length = blocks.length * k := by
  induction blocks with
  | nil => simp
  | cons b tail ih =>
    have hb := sizes b (by simp)
    have ht := ih (fun v hv => sizes v (by simp [hv]))
    simp [hb, ht, Nat.succ_mul, Nat.add_comm]

/-- Twelve three-mate nonpivot hosts with disjoint mate lists exhaust the 36
other positive marks of a saturated maximum. -/
theorem twelve_triples_cover {α : Type u} (blocks : List (List α)) (mates : List α)
    (number : blocks.length = 12) (sizes : ∀ b ∈ blocks, b.length = 3)
    (distinct : blocks.flatten.Nodup) (inside : blocks.flatten ⊆ mates)
    (total : mates.length = 36) {x : α} (hx : x ∈ mates) :
    ∃ b ∈ blocks, x ∈ b := by
  have len := length_of_equal_blocks blocks 3 sizes
  have member : x ∈ blocks.flatten := by
    apply Classical.byContradiction
    intro missing
    have nd : (x :: blocks.flatten).Nodup := List.nodup_cons.mpr ⟨missing, distinct⟩
    have sub : x :: blocks.flatten ⊆ mates := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | h
      · exact hx
      · exact inside h
    have bound := nd.length_le_of_subset sub
    simp [len, number, total] at bound
  exact List.mem_flatten.mp member

/-- A mate outside every already fixed double-maximum group must be covered by
a group from the remaining list of single-maximum hosts. -/
theorem unresolved_mate_requires_single {α : Type u}
    (double single : List (List α)) (mates : List α)
    (number : (double ++ single).length = 12)
    (sizes : ∀ b ∈ double ++ single, b.length = 3)
    (distinct : (double ++ single).flatten.Nodup)
    (inside : (double ++ single).flatten ⊆ mates) (total : mates.length = 36)
    {x : α} (hx : x ∈ mates) (unseen : ∀ b ∈ double, x ∉ b) :
    ∃ b ∈ single, x ∈ b := by
  obtain ⟨b, hb, xb⟩ := twelve_triples_cover (double ++ single) mates number sizes distinct inside total hx
  rcases List.mem_append.mp hb with old | fresh
  · exact (unseen b old xb).elim
  · exact ⟨b, fresh, xb⟩

/-- The 37 disjoint four-point lines of the pivot quotient leave at most 216
of the 364 directions available for nonpivot ordinary points. -/
theorem quotient_ordinary_budget {α : Type u} (pencil : List (List α))
    (ordinary directions : List α) (number : pencil.length = 37)
    (width : ∀ line ∈ pencil, line.length = 4)
    (distinct : (pencil.flatten ++ ordinary).Nodup)
    (inside : pencil.flatten ++ ordinary ⊆ directions)
    (dimension : directions.length = 364) :
    ordinary.length ≤ 216 := by
  have n := length_of_equal_blocks pencil 4 width
  have lower := distinct.length_le_of_subset inside
  rw [List.length_append, n, number, dimension] at lower
  omega

end W102.SaturatedStarCover
#print axioms W102.SaturatedStarCover.twelve_triples_cover
#print axioms W102.SaturatedStarCover.unresolved_mate_requires_single
#print axioms W102.SaturatedStarCover.quotient_ordinary_budget
