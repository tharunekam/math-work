import AsymmetricNearRectangles

namespace SquareAdditiveCertificates

/-- A certified natural grid has a square at exactly the cells outside its
specified missing position. The quantifier ranges over all natural roots. -/
theorem square_iff_unmarked (g : NearGrid) (h : Certified g) (i j : Fin 5) :
    (∃ z : Nat, z*z = cell g i j) ↔
      ¬ (i.val = g.missingRow ∧ j.val = g.missingCol) := by
  obtain ⟨_, _, _, _, _, _, hcells⟩ := h
  have hc := hcells i j
  dsimp only at hc
  by_cases marked : i.val = g.missingRow ∧ j.val = g.missingCol
  · rw [if_pos marked] at hc
    exact ⟨fun e => False.elim ((noSquareBetween _ _ hc.1 hc.2) e),
      fun hnot => False.elim (hnot marked)⟩
  · rw [if_neg marked] at hc
    exact ⟨fun _ => marked, fun _ => ⟨displayedRoot g i j, hc.symm⟩⟩

end SquareAdditiveCertificates
