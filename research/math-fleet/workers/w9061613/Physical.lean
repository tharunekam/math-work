import OMAStatements.S_oeis_a214294

open OMA.S_oeis_a214294

namespace PentominoPhysical

/-- Top left of the bounding square, followed by the two corner bits. -/
abbrev Slot (n : ℕ) := Fin (n - 2) × Fin (n - 2) × Fin 2 × Fin 2

def footprint {n : ℕ} (q : Slot n) : Finset (ℕ × ℕ) :=
  vCells q.1.val q.2.1.val q.2.2.1.val q.2.2.2.val

theorem has_slot {n : ℕ} {t : Finset (ℕ × ℕ)} (ht : t ∈ placements n) :
    ∃ q : Slot n, footprint q = t := by
  obtain ⟨i, j, a, b, hi, hj, ha, hb, rfl⟩ := ht
  exact ⟨(⟨i, by omega⟩, ⟨j, by omega⟩, ⟨a, by omega⟩, ⟨b, by omega⟩), rfl⟩

/-- Choose one index for each physical tile. Thus the bridge does not
require an auxiliary proof that different encodings yield different tiles. -/
theorem physical_assignment {n : ℕ} {F : Finset (Finset (ℕ × ℕ))}
    (pack : IsPacking n F) :
    ∃ active : Slot n → Prop,
      (∀ p : ℕ × ℕ, p ∈ F.biUnion id ↔ ∃ q, active q ∧ p ∈ footprint q) ∧
      (∀ p : ℕ × ℕ, ∀ q r, active q → active r →
        p ∈ footprint q → p ∈ footprint r → q = r) := by
  classical
  let rep (t : {t // t ∈ F}) : Slot n := Classical.choose (has_slot (pack.1 t.val t.property))
  have represents (t : {t // t ∈ F}) : footprint (rep t) = t.val :=
    Classical.choose_spec (has_slot (pack.1 t.val t.property))
  refine ⟨Set.range rep, ?_, ?_⟩
  · intro p
    constructor
    · intro hp
      obtain ⟨t, ht, hpt⟩ := Finset.mem_biUnion.mp hp
      refine ⟨rep ⟨t, ht⟩, ⟨⟨t, ht⟩, rfl⟩, ?_⟩
      simpa only [represents] using hpt
    · rintro ⟨_, ⟨t, rfl⟩, hp⟩
      exact Finset.mem_biUnion.mpr ⟨t.val, t.property, by simpa only [represents] using hp⟩
  · rintro p _ _ ⟨t, rfl⟩ ⟨u, rfl⟩ ht hu
    rw [represents] at ht hu
    by_contra hne
    have different : t.val ≠ u.val := fun h => hne (congrArg rep (Subtype.ext h))
    exact Finset.disjoint_left.mp (pack.2 t.property u.property different) ht hu

/-- A selected tile through a point exactly complements the corresponding
hole indicator on the finite board. This gives the covering clause per cell. -/
theorem exact_board_occupancy {n : ℕ} {F : Finset (Finset (ℕ × ℕ))}
    (pack : IsPacking n F) :
    ∃ active : Slot n → Prop,
      (∀ p ∈ (Finset.range n) ×ˢ (Finset.range n),
        (p ∈ (((Finset.range n) ×ˢ (Finset.range n)) \ F.biUnion id)) ↔
          ¬ ∃ q, active q ∧ p ∈ footprint q) ∧
      (∀ p : ℕ × ℕ, ∀ q r, active q → active r →
        p ∈ footprint q → p ∈ footprint r → q = r) := by
  obtain ⟨active, cover, unique⟩ := physical_assignment pack
  refine ⟨active, ?_, unique⟩
  intro p hp
  rw [Finset.mem_sdiff, and_iff_right hp, cover]

end PentominoPhysical

#print axioms PentominoPhysical.physical_assignment
#print axioms PentominoPhysical.exact_board_occupancy
