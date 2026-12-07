import BaseReflectionCapacity
import RelativeMirrorRare
import RelativeFieldGenerators

namespace Erdos132.FixedBaseRelativeBudget
open Finset CircleFieldTower ArbitraryFieldRows BaseReflectionCapacity RelativeMirrorBudget
open scoped ComplexConjugate Classical

/-- The retained finite base alone determines the exact loss term in
the weighted inequality. No choice of a reflection or externally
supplied upper bound for overlaps occurs in the assumptions. -/
theorem distances (s : ℕ) (U : ℕ → Finset ℂ) (K : ℕ → IntermediateField ℚ ℂ)
    (p : ℕ → ℂ) (two : 2 ≤ (U 0).card)
    (step : ∀ j < s, U (j+1) = insert (p j) (U j))
    (no : ∀ j < s, OutsideQuadratics (K j) (p j))
    (bk : ∀ j < s, ∀ x ∈ U j, x ∈ K j) (ck : ∀ j < s, ∀ x ∈ U j, conj x ∈ K j) :
    (spectrum (U 0)).card + s*(U 0).card + triangular s ≤
      (spectrum (U s)).card + (∑ j ∈ range s, debit (K j) (U j) (p j))*capacity (U 0) :=
  weighted s (capacity (U 0)) U K p (lower two) two (bound (U 0)) step no bk ck

/-- Every field rank bounded by the size of a compressed generating set
satisfies the exact even- and odd-rank minima. -/
theorem parity (s : ℕ) (U : ℕ → Finset ℂ) (K : ℕ → IntermediateField ℚ ℂ)
    (p : ℕ → ℂ) (two : 2 ≤ (U 0).card)
    (step : ∀ j < s, U (j+1) = insert (p j) (U j))
    (no : ∀ j < s, OutsideQuadratics (K j) (p j))
    (bk : ∀ j < s, ∀ x ∈ U j, x ∈ K j) (ck : ∀ j < s, ∀ x ∈ U j, conj x ∈ K j) :
    ∀ r : ℕ,
      (2*r ≤ (RelativeFieldGenerators.generators K U p s).card →
        (spectrum (U 0)).card+r*(U 0).card+triangular r ≤ (spectrum (U s)).card) ∧
      (2*r+1 ≤ (RelativeFieldGenerators.generators K U p s).card →
        (spectrum (U 0)).card+(r+1)*(U 0).card+triangular (r+1) ≤
          (spectrum (U s)).card+capacity (U 0)) := by
  have cap := upper (U 0)
  have budget := distances s U K p two step no bk ck
  have generators := RelativeFieldGenerators.card K U p s
  intro r
  constructor
  · intro rank
    exact even_rank cap (by omega) budget
  · intro rank
    exact odd_rank cap (by omega) budget

end Erdos132.FixedBaseRelativeBudget
#print axioms Erdos132.FixedBaseRelativeBudget.distances
#print axioms Erdos132.FixedBaseRelativeBudget.parity
