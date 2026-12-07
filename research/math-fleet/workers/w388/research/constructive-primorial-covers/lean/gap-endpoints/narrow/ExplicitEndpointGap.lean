prelude
import BitNumerical10070
import EndpointPair

namespace W388BitNumerical10070

/-- The positive integers that survive division by every nontrivial
    integer at or below the fixed cutoff. -/
def SurvivesThrough (cutoff n : Nat) : Prop :=
  ∀ d, 2 ≤ d → d ≤ cutoff → ¬d ∣ n

/-- This particular interval has two surviving exterior sites separated
    by exactly 760696 and no surviving interior site. -/
theorem explicit_endpoint_gap :
    SurvivesThrough 105533 anchor ∧ SurvivesThrough 105533 (anchor+760696) ∧
    ∀ m, anchor < m → m < anchor+760696 → ¬ SurvivesThrough 105533 m := by
  refine ⟨endpointLeft,endpointRight,?_⟩
  intro m lower upper survives
  have positive : 1 ≤ m-anchor := by omega
  have bounded : m-anchor ≤ 760695 := by omega
  obtain ⟨d,nontrivial,small,divides⟩ := small_divisors (m-anchor) positive bounded
  have eq : anchor + (m-anchor) = m := by omega
  exact survives d nontrivial small (eq ▸ divides)

#print axioms explicit_endpoint_gap

end W388BitNumerical10070
