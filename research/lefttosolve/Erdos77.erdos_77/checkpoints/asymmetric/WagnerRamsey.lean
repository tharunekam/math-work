import RamseyDegreeWindow

namespace Erdos77Wagner

private def step (v w : Fin 8) : Prop :=
  w.val = (v.val + 1) % 8 ∨ w.val = (v.val + 4) % 8

private instance : DecidableRel step := fun v w =>
  inferInstanceAs (Decidable (w.val = (v.val + 1) % 8 ∨ w.val = (v.val + 4) % 8))

/-- The eight-cycle with the four opposite pairs added. -/
def wagner : SimpleGraph (Fin 8) := SimpleGraph.fromRel step

instance : DecidableRel wagner.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel step).Adj)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem wagner_avoids : wagner.CliqueFree 3 ∧ wagnerᶜ.CliqueFree 4 := by
  constructor
  · apply SimpleGraph.cliqueFinset_eq_empty_iff.mp
    decide
  · apply SimpleGraph.cliqueFinset_eq_empty_iff.mp
    decide

theorem classicalRamsey_three_four_eq_nine : SimpleGraph.classicalRamsey 3 4 = 9 := by
  apply le_antisymm Erdos77DegreeWindow.classicalRamsey_three_four_le_nine
  by_contra h
  have hR : SimpleGraph.classicalRamsey 3 4 ≤ (Finset.univ : Finset (Fin 8)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card wagner 3 4 Finset.univ hR with
    ⟨s, _, hs⟩ | ⟨s, _, hs⟩
  · exact wagner_avoids.1 s hs
  · exact wagner_avoids.2 s hs

end Erdos77Wagner

#print axioms Erdos77Wagner.wagner_avoids
#print axioms Erdos77Wagner.classicalRamsey_three_four_eq_nine
