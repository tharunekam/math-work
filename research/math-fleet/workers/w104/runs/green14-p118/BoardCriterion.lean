import PropagationSound

namespace Green14Packed.Sweep

/-- The conclusion of W04's extended-board obstruction, spelled out so this
module can build without importing the hierarchy of canonical reductions. -/
def ExtendedAP (c : Nat → Bool) : Prop :=
  ∃ (v : Bool) (a d : Nat), 0 < d ∧ a + (if v then 2 else 14) * d < 218 ∧
    ∀ t : Fin 15, t.val ≤ (if v then 2 else 14) → c (a+t.val*d) = v

theorem noRed_of_noExtendedAP {c : Nat → Bool} (avoid : ¬ ExtendedAP c) :
    NoRedTriples c := by
  intro a d hd last three
  apply avoid
  refine ⟨true, a, d, hd, last, ?_⟩
  intro t ht
  have bound : t.val ≤ 2 := ht
  rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with z | o | e
  · simpa [z] using three.1
  · simpa [o] using three.2.1
  · simpa [e] using three.2.2

theorem noBlue_of_noExtendedAP {c : Nat → Bool} (avoid : ¬ ExtendedAP c) :
    NoBlueRuns c := by
  intro a d hd last
  by_contra missing
  apply avoid
  refine ⟨false,a,d,hd,last,?_⟩
  intro t _
  cases ht : c (a+t.val*d) with
  | false => rfl
  | true => exact False.elim (missing ⟨t,ht⟩)

theorem board_obstruction_of_refutation
    (refute : ∀ c : Nat → Bool, c 118 = true → c 217 = true →
      (∀ p : Nat, 108 ≤ p → p < 118 → c p = false) →
      NoRedTriples c → NoBlueRuns c → False) :
    ∀ c : Nat → Bool, c 118 = true → c 217 = true →
      (∀ p : Nat, 108 ≤ p → p < 118 → c p = false) → ExtendedAP c := by
  intro c first last gap
  by_contra avoid
  exact refute c first last gap (noRed_of_noExtendedAP avoid) (noBlue_of_noExtendedAP avoid)

#print axioms board_obstruction_of_refutation

end Green14Packed.Sweep
