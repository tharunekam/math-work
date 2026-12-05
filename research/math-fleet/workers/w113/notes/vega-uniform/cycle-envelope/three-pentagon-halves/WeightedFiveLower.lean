import WeightedFivePivot0
import WeightedFivePivot1
import WeightedFivePivot2
import WeightedFivePivot3
import WeightedFivePivot4

open scoped BigOperators
namespace VegaWeightedFive
noncomputable section

private def graph : SimpleGraph (Fin 5) where
  Adj := VegaBalancedCollapse.cycleAdj
  symm := ⟨by intro i j h; exact h.elim Or.inr Or.inl⟩
  loopless := ⟨by intro i; fin_cases i <;> decide⟩

private instance : DecidableRel graph.Adj := by change DecidableRel VegaBalancedCollapse.cycleAdj; infer_instance

theorem policy_lower (d : Point) (positive : ∀ i, 0 < d i) (K : ℝ) (below : BelowCandidates d K)
    (p : Fin 5) (F : Finset (Fin 5)) (missing : p ∉ F)
    (lo : 0 ≤ total d - ∑ j ∈ F, capacity d j)
    (hi : total d - ∑ j ∈ F, capacity d j ≤ capacity d p) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) p F) := by
  fin_cases p
  · exact pivot0_lower d positive K below F missing lo hi
  · exact pivot1_lower d positive K below F missing lo hi
  · exact pivot2_lower d positive K below F missing lo hi
  · exact pivot3_lower d positive K below F missing lo hi
  · exact pivot4_lower d positive K below F missing lo hi

private theorem graph_energy (x : Point) : VegaBox.orderedEnergy graph x = 2 * energy x := by
  have e := energy_eq x
  change VegaBox.orderedEnergy graph x / 2 = energy x at e
  linarith only [e]

/-- Every arbitrary real selector in the light chamber is bounded below by
each common lower bound on the ten explicit candidate energies. -/
theorem all_real_halves_lower (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K) (x : Point)
    (fit : ∀ i, 0 ≤ x i ∧ x i ≤ capacity d i) (mass : (∑ i, x i) = total d) :
    K ≤ energy x := by
  obtain ⟨p,F,missing,_,lo,hi,_,_,compare⟩ :=
    VegaBox.exists_policy_no_larger graph (capacity d) x (total d) fit mass
  have e := policy_lower d positive K below p F missing lo hi
  rw [graph_energy, graph_energy] at compare
  linarith only [e, compare]

end
end VegaWeightedFive
#print axioms VegaWeightedFive.all_real_halves_lower
