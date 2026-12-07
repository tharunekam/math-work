prelude
import Init.Omega

namespace W388IntervalAssembly

/-- No divisor in the specified nontrivial range reaches the site. -/
def SurvivesThrough (cutoff site : Nat) : Prop :=
  ∀ d, 2 ≤ d → d ≤ cutoff → ¬ d ∣ site

/-- Two surviving endpoints and divisors on every intervening offset
    certify a pair of consecutive survivors. -/
theorem consecutive {cutoff anchor len : Nat}
    (left : SurvivesThrough cutoff anchor)
    (right : SurvivesThrough cutoff (anchor+(len+1)))
    (inside : ∀ i, 1 ≤ i → i ≤ len →
      ∃ d, 2 ≤ d ∧ d ≤ cutoff ∧ d ∣ anchor+i) :
    SurvivesThrough cutoff anchor ∧ SurvivesThrough cutoff (anchor+(len+1)) ∧
    ∀ n, anchor < n → n < anchor+(len+1) → ¬ SurvivesThrough cutoff n := by
  refine ⟨left,right,?_⟩
  intro n lower upper survives
  have pos : 1 ≤ n-anchor := by omega
  have bound : n-anchor ≤ len := by omega
  obtain ⟨d,nontrivial,small,divides⟩ := inside (n-anchor) pos bound
  have eq : anchor+(n-anchor) = n := by omega
  exact survives d nontrivial small (eq ▸ divides)

#print axioms consecutive

end W388IntervalAssembly
