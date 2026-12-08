import Init

namespace PrimitiveSelector

/-- Two lists with no repeats among the residues below p share a residue if their
combined length exceeds p. -/
theorem residue_in_both {p : Nat} {xs ys : List Nat} (hx : xs.Nodup) (hy : ys.Nodup)
    (bx : ∀ x ∈ xs, x < p) (by' : ∀ y ∈ ys, y < p)
    (hlen : p < xs.length + ys.length) : ∃ a, a ∈ xs ∧ a ∈ ys := by
  apply Classical.byContradiction
  intro hn
  have nd : (xs ++ ys).Nodup := List.nodup_append.mpr ⟨hx, hy, by
    intro a ha b hb hab
    exact hn ⟨a, ha, hab ▸ hb⟩⟩
  have sub : xs ++ ys ⊆ List.range p := by
    intro a ha
    apply List.mem_range.mpr
    exact (List.mem_append.mp ha).elim (bx a) (by' a)
  have card := nd.length_le_of_subset sub
  simp only [List.length_append, List.length_range] at card
  omega

#print axioms residue_in_both

end PrimitiveSelector
