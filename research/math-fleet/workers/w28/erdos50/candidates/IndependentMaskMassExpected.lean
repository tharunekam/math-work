import Mathlib

namespace MathFleet.W28.IndependentMasks

/-- Expectation on nonmodal-bit indicators with independent success probabilities. -/
def average : List ℝ → (List Bool → ℝ) → ℝ
  | [], f => f []
  | p :: ps, f =>
      (1 - p) * average ps (fun w => f (false :: w)) +
        p * average ps (fun w => f (true :: w))

/-- Contribution of the mask which has the modal state in every coordinate. -/
def modalContribution : List ℝ → (List Bool → ℝ) → ℝ
  | [], f => f []
  | p :: ps, f => (1 - p) * modalContribution ps (fun w => f (false :: w))

/-- Values on neighboring masks sum to at most one. The indicator of any
independent set in the hypercube is a special case. -/
def independentValues : List ℝ → (List Bool → ℝ) → Prop
  | [], f => 0 ≤ f [] ∧ f [] ≤ 1
  | _ :: ps, f =>
      independentValues ps (fun w => f (false :: w)) ∧
      independentValues ps (fun w => f (true :: w)) ∧
      ∀ w : List Bool, w.length = ps.length → f (false :: w) + f (true :: w) ≤ 1

end MathFleet.W28.IndependentMasks

open MathFleet.W28.IndependentMasks

def W28Expected : Prop :=
  ∀ (ps : List ℝ) (f : List Bool → ℝ),
    (∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1 / 2) → independentValues ps f →
    0 ≤ modalContribution ps f ∧ 2 * average ps f ≤ 1 + modalContribution ps f
