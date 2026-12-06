import FleetHelpers.CyclicBlocks
import FleetHelpers.RoundedDeletion

namespace FleetHelpers.OrdinarySeventeen

theorem cyclic_lower :
    405 ≤ Hypergraph.cliqueExtremalNumber 17 3 4 ∧
    486 ≤ Hypergraph.cliqueExtremalNumber 18 3 4 :=
  ⟨CyclicBlocks.finite_bound 6 6 5, CyclicBlocks.finite_bound 6 6 6⟩

theorem eighteen_of_seventeen (upper : Hypergraph.cliqueExtremalNumber 17 3 4 ≤ 405) :
    Hypergraph.cliqueExtremalNumber 17 3 4 = 405 ∧
    Hypergraph.cliqueExtremalNumber 18 3 4 = 486 :=
  ⟨le_antisymm upper cyclic_lower.1,
   le_antisymm (RoundedDeletion.bound_spec (by decide : 3 ≤ 17) upper 1) cyclic_lower.2⟩

theorem mixed_score_upper {E A B : ℕ} (ordinary : E ≤ 405) (score : B = 2*E+A)
    (deletions : 14*B+A ≤ 17*757) : B ≤ 911 := by omega

theorem scores_above_five_ninths {B : ℕ} (upper : B ≤ 911)
    (strict : 5*17^3 < 27*B) : B = 910 ∨ B = 911 := by omega

end FleetHelpers.OrdinarySeventeen
