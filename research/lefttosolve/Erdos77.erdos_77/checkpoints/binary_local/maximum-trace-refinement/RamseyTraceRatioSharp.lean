import RamseyTraceGeneric
import RamseyTraceOptimized

namespace Erdos77Traces

open SimpleGraph

/-- Block factors 67 and 70 certify the narrower trace width k/25.
The bound remains strictly below the classical first-moment lower. -/
theorem small_cost_twenty_five {k : ℕ} (hk : 1400≤k) :
    k.choose (k/25) * (k+k/25).choose (k/25) < diagonalRamsey k := by
  have left := choose_tilted 24 (k-k/25) (k/25)
  rw [show k-k/25+k/25=k by omega] at left
  have b := Erdos77TracePower.trace_cost_twenty_five k _ _ hk left (choose_tilted 25 k (k/25))
  exact b.trans_lt (Erdos77FirstMoment.two_pow_lt_diagonalRamsey ((k-2)/2) k (by omega) (by omega))

theorem degree_cap_twenty_five {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1400≤k) (v : V)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1)) :
    (G.neighborFinset v).card ≤ 27*(diagonalRamsey k-1) :=
  degree_cap_of_cost G (t := k/25) (q := 25) (by omega) (by omega)
    (by have h := small_cost_twenty_five hk; omega) v red blue

/-- Explicit large-index vertex-deletion bound for diagonal cliques. -/
theorem diagonal_successor_fifty_four {k : ℕ} (hk : 1400≤k) :
    diagonalRamsey (k+1) ≤ 54*diagonalRamsey k := by
  classical
  by_contra! large
  obtain ⟨G,red,blue⟩ := Erdos77Bounds.exists_ramseyFree_of_lt
    (show 54*diagonalRamsey k < classicalRamsey (k+1) (k+1) from large)
  have base := Erdos77Bounds.le_diagonalRamsey k
  let v : Fin (54*diagonalRamsey k) := ⟨0,by omega⟩
  have redDegree := degree_cap_twenty_five G hk v red blue
  have blueDegree := degree_cap_twenty_five Gᶜ hk v blue (by simpa using red)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at redDegree blueDegree
  rw [SimpleGraph.degree_compl,Fintype.card_fin] at blueDegree
  omega

end Erdos77Traces

#print axioms Erdos77Traces.small_cost_twenty_five
#print axioms Erdos77Traces.degree_cap_twenty_five
#print axioms Erdos77Traces.diagonal_successor_fifty_four
