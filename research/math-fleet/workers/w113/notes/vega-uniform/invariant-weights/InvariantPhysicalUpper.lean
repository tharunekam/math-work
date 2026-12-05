import InvariantSubdivisionCoverage
import InvariantAverageLeaf
import InvariantHeavyLeaf
import InvariantPolicyTransferLeaves

open scoped BigOperators
namespace VegaInvariantSubdivision.Leaf
open VegaInvariantSubdivision VegaInvariantSubdivision.Real VegaInvariantPolicies W113Vega13

noncomputable section

/-- A physical half has cost at most the bound, and a weighting whose every half
costs at least the bound must lie on the specified line of capacities. -/
def InvariantUpper (w : Fin 4 → ℝ) : Prop :=
  (∃ s : Vertex → ℝ, Feasible (onOriginal (cap w)) s ∧
    W113Vega13.AffineSelectors.energy Adj s / 2 ≤ 3/160) ∧
  ((∀ s : Vertex → ℝ, Feasible (onOriginal (cap w)) s →
    3/160 ≤ W113Vega13.AffineSelectors.energy Adj s / 2) →
    w 3 = 1/8 ∧ w 2 = 1/10 ∧ w 0 + w 1 = 1/10)

private theorem upper_of_strict (w : Fin 4 → ℝ) (s : Vertex → ℝ)
    (fit : Feasible (onOriginal (cap w)) s)
    (strict : W113Vega13.AffineSelectors.energy Adj s / 2 < 3/160) : InvariantUpper w :=
  ⟨⟨s,fit,strict.le⟩,fun lower => ((not_lt_of_ge (lower s fit)) strict).elim⟩

theorem interpret_original_leaf (c : Cell) (q : Choice) (wf : WellFormed c)
    (valid : verify c q = true) (w : Fin 4 → ℝ) (inside : Contains c w) :
    InvariantUpper w := by
  cases q with
  | average =>
    obtain ⟨⟨s,fit,cost⟩,rigid⟩ := average_original c wf valid w inside
    exact ⟨⟨s,fit,by nlinarith only [cost,sq_nonneg (w 3 - (1/8:ℝ))]⟩,rigid⟩
  | heavy m =>
    obtain ⟨s,fit,cost⟩ := heavy_original c m wf valid w inside
    exact upper_of_strict w s fit (lt_of_le_of_lt cost (by norm_num))
  | policy m j =>
    obtain ⟨s,fit,cost⟩ := policy_original c m j wf valid w inside
    have dpos : 0 < (c.den : ℝ) := by exact_mod_cast wf.1
    exact upper_of_strict w s fit (lt_of_le_of_lt cost (sub_lt_self _ (by positivity)))
  | transfer m j =>
    obtain ⟨s,fit,cost⟩ := transfer_original c m j wf valid w inside
    have dpos : 0 < (c.den : ℝ) := by exact_mod_cast wf.1
    exact upper_of_strict w s fit (lt_of_le_of_lt cost (sub_lt_self _ (by positivity)))

/-- The finite partition supplies a feasible real half on the registered graph
for every normalized weighting constant on the four automorphism orbits. -/
theorem original_invariant_upper (w : Fin 4 → ℝ) (pos : ∀ i, 0 ≤ w i)
    (norm : 4*w 0 + 4*w 1 + w 2 + 4*w 3 = 1) : InvariantUpper w :=
  original_cover interpret_original_leaf w pos norm

theorem original_invariant_gap (w : Fin 4 → ℝ) (pos : ∀ i, 0 ≤ w i)
    (norm : 4*w 0 + 4*w 1 + w 2 + 4*w 3 = 1) :
    ∃ s : Vertex → ℝ, Feasible (onOriginal (cap w)) s ∧
      W113Vega13.AffineSelectors.energy Adj s / 2 + 1/800 ≤ 1/50 := by
  obtain ⟨s,fit,cost⟩ := (original_invariant_upper w pos norm).1
  exact ⟨s,fit,by linarith only [cost]⟩

end
end VegaInvariantSubdivision.Leaf
#print axioms VegaInvariantSubdivision.Leaf.interpret_original_leaf
#print axioms VegaInvariantSubdivision.Leaf.original_invariant_upper
#print axioms VegaInvariantSubdivision.Leaf.original_invariant_gap
