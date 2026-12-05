import Std

namespace FleetHelpers.ElevenIntersection

/-- The two outsider-colour covers and the six-vertex local table imply this
    disjunction for the number of outsider triples and outsider holes. -/
def CoverBound (F K : Nat) : Prop :=
  F = 0 ∨ (2 ≤ K ∧ F ≤ 4) ∨ (4 ≤ K ∧ F ≤ 7) ∨ (6 ≤ K ∧ F ≤ 10) ∨
  (8 ≤ K ∧ F ≤ 12) ∨ (10 ≤ K ∧ F ≤ 13) ∨ (12 ≤ K ∧ F ≤ 14)

theorem core_at_least_98 (E F K I D : Nat) (budget : 2 * D + I + 3 ≤ K)
    (count : E + D + F = 104 + K) (cover : CoverBound F K) : 98 ≤ E := by
  rcases cover with h | h | h | h | h | h | h <;> omega

theorem equality_profiles (F K I D : Nat) (budget : 2 * D + I + 3 ≤ K)
    (count : 98 + D + F = 104 + K) (cover : CoverBound F K) :
    (F = 12 ∧ K = 8 ∧ D = 2 ∧ I ≤ 1) ∨
    (F = 12 ∧ K = 9 ∧ D = 3 ∧ I = 0) ∨
    (F = 13 ∧ K = 10 ∧ D = 3 ∧ I ≤ 1) ∨
    (F = 13 ∧ K = 11 ∧ D = 4 ∧ I = 0) ∨
    (F = 14 ∧ K = 12 ∧ D = 4 ∧ I ≤ 1) ∨
    (F = 14 ∧ K = 13 ∧ D = 5 ∧ I = 0) := by
  rcases cover with h | h | h | h | h | h | h <;> omega

end FleetHelpers.ElevenIntersection
#print axioms FleetHelpers.ElevenIntersection.core_at_least_98
#print axioms FleetHelpers.ElevenIntersection.equality_profiles
