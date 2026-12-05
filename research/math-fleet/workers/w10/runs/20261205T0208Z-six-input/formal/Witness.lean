import OMAStatements.S_mo_511399

namespace MO511399.Witness

/-- A table of distinct positive inputs and exact square roots suffices for the catalogue goal. -/
theorem six
    (a : Fin 3 → ℕ) (ha : Function.Injective a) (hpos : ∀ i, 0 < a i)
    (x root : Fin 6 → ℕ) (hx : Function.Injective x) (xpos : ∀ i, 0 < x i)
    (hroot : ∀ j, (∏ i, (a i * x j + 1)) = root j * root j) :
    type_of% @OMA.S_mo_511399.main := by
  refine ⟨a, ha, hpos, ?_⟩
  have incl : Set.range x ⊆ {n : ℕ | 0 < n ∧ IsSquare (∏ i, (a i * n + 1))} := by
    rintro n ⟨j, rfl⟩
    exact ⟨xpos j, root j, hroot j⟩
  simpa using (hx.encard_range.trans (Set.encard_le_encard incl))

end MO511399.Witness

#print axioms MO511399.Witness.six
