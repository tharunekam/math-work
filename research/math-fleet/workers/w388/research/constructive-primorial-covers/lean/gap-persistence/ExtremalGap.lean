prelude
import NormalizeGap

namespace W388GapPersistence

/-- All sites in the translated interval of the stated length fail to be
    coprime. The anchor itself is outside the interval. -/
def NonunitRun (m anchor length : Nat) : Prop :=
  ∀ i, 1 ≤ i → i ≤ length → ¬ m.Coprime (anchor+i)

/-- A longest translated block of nonunits has coprime endpoints.
    At the left edge of the natural numbers the preceding anchor may be
    taken one full period to the right. -/
theorem extremal_endpoints {m a length : Nat} (positive : 0 < m)
    (covered : NonunitRun m a length)
    (no_longer : ∀ b, ¬ NonunitRun m b (length+1)) :
    m.Coprime a ∧ m.Coprime (a+length+1) := by
  constructor
  · apply Classical.byContradiction
    intro left
    apply no_longer (a+m-1)
    intro i hi top
    have shifted : a+m-1+i = (a+(i-1))+m := by omega
    rw [shifted]
    intro unit
    have old : m.Coprime (a+(i-1)) := by
      simpa only [Nat.Coprime, Nat.gcd_add_self_right] using unit
    rcases Nat.eq_or_lt_of_le hi with eq | lt
    · have zero : i-1 = 0 := by omega
      exact left (by simpa only [zero,Nat.add_zero] using old)
    · exact covered (i-1) (by omega) (by omega) old
  · apply Classical.byContradiction
    intro right
    apply no_longer a
    intro i lo top unit
    rcases Nat.eq_or_lt_of_le top with eq | lt
    · exact right (by simpa only [eq,Nat.add_assoc] using unit)
    · exact covered i lo (by omega) unit

/-- A longest run of at least two nonunits gives an ordinary maximal-width
    gap in the first period. This includes a run whose given anchor is zero. -/
theorem extremal_ordinary_gap {m a length : Nat} (modulus : 2 ≤ m)
    (two : 2 ≤ length) (covered : NonunitRun m a length)
    (no_longer : ∀ b, ¬ NonunitRun m b (length+1)) :
    IsGap m (a % m) (a % m+(length+1)) := by
  obtain ⟨left,right⟩ := extremal_endpoints (by omega) covered no_longer
  exact normalize_long_gap modulus (by omega) left (by simpa only [Nat.add_assoc] using right)
    (fun i lo hi => covered i lo (by omega))

/-- Every ordinary gap contributes its entire interior to the same
    translated nonunit-run maximum. -/
theorem gap_interior {m a b : Nat} (gap : IsGap m a b) :
    NonunitRun m a (b-a-1) := by
  intro i lo hi
  have lt := gap.1
  exact gap.2.2.2.2 (a+i) (by omega) (by omega)

#print axioms extremal_endpoints
#print axioms extremal_ordinary_gap
#print axioms gap_interior

end W388GapPersistence
