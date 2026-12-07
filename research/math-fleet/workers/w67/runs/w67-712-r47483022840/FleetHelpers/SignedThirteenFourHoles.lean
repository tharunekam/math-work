prelude
import Init.Omega

namespace FleetHelpers.SignedThirteenFourHoles

def Fork (arc : Nat → Nat → Bool) (a b c : Nat) : Prop :=
  (arc a b = true ∧ arc a c = true) ∨
  (arc b a = true ∧ arc b c = true) ∨
  (arc c a = true ∧ arc c b = true)

theorem exceptional_link_ordinary (x : Int) (maximum : x ≤ 1)
    (complement : 69 - x ≤ 68) : x = 1 := by omega

theorem zero_ordinary_pair (ordinary : Int)
    (pair_identity : ordinary - 1 = -1) : ordinary = 0 := by omega

/-- Two points in an ordinary link provide a choice outside the source row. -/
theorem choose_outside_row (arc : Nat → Nat → Bool) (a x y : Nat)
    (ordinary_link : ¬ Fork arc a x y) :
    ∃ v, (v = x ∨ v = y) ∧ arc a v = false := by
  cases hx : arc a x with
  | false => exact ⟨x, Or.inl rfl, hx⟩
  | true =>
    cases hy : arc a y with
    | false => exact ⟨y, Or.inr rfl, hy⟩
    | true => exact False.elim (ordinary_link (Or.inl ⟨hx, hy⟩))

theorem incoming_from_pair (arc : Nat → Nat → Bool) (a b x : Nat)
    (pair_fork : Fork arc a b x)
    (no_reverse : arc b a = false) (not_outgoing : arc a x = false) :
    arc x a = true := by
  rcases pair_fork with first | second | third
  · have contradiction : false = true := not_outgoing.symm.trans first.2
    cases contradiction
  · have contradiction : false = true := no_reverse.symm.trans second.1
    cases contradiction
  · exact third.1

/-- An ordinary link cannot contain three incoming vertices in a fork-covered four-set. -/
theorem incoming_quadruple_impossible (arc : Nat → Nat → Bool) (a x y z : Nat)
    (xa : arc x a = true) (ya : arc y a = true) (za : arc z a = true)
    (xy : ¬ Fork arc a x y) (xz : ¬ Fork arc a x z) (yz : ¬ Fork arc a y z)
    (covered : Fork arc a x y ∨ Fork arc a x z ∨
      Fork arc a y z ∨ Fork arc x y z) : False := by
  rcases covered with first | second | third | last
  · exact xy first
  · exact xz second
  · exact yz third
  · rcases last with from_x | from_y | from_z
    · exact xy (Or.inr (Or.inl ⟨xa, from_x.1⟩))
    · exact xy (Or.inr (Or.inr ⟨ya, from_y.1⟩))
    · exact xz (Or.inr (Or.inr ⟨za, from_z.1⟩))

end FleetHelpers.SignedThirteenFourHoles

#print axioms FleetHelpers.SignedThirteenFourHoles.exceptional_link_ordinary
#print axioms FleetHelpers.SignedThirteenFourHoles.choose_outside_row
#print axioms FleetHelpers.SignedThirteenFourHoles.incoming_from_pair
#print axioms FleetHelpers.SignedThirteenFourHoles.incoming_quadruple_impossible
