import RamseyInverseLimits

namespace Erdos77Inverse

open Filter Erdos77Bounds Erdos77Research Erdos77RamseyDrift
open scoped Topology

private theorem clone_for_strict_step {k : ℕ} (big : 2≤k) :
    SimpleGraph.diagonalRamsey k<SimpleGraph.diagonalRamsey (k+1) :=by
  classical
  let R:=SimpleGraph.diagonalRamsey k
  have rp : 2≤R:=big.trans (le_diagonalRamsey k)
  obtain ⟨G,red,blue⟩:=exists_critical_graph (show 0<k by omega)
  let v : Fin (R-1):=⟨0,by omega⟩
  let C:=joinedClone G v
  have cr : C.CliqueFree (k+1):=
    (joinedClone_cliqueFree_iff (red.mono (Nat.le_succ k)) v).mpr (fun S _ hit=>red S hit)
  have cb : Cᶜ.CliqueFree (k+1):=(compl_joinedClone_cliqueFree blue v).mono (Nat.le_succ k)
  by_contra! bad
  have card : SimpleGraph.diagonalRamsey (k+1)≤Fintype.card (Option (Fin (R-1))):=by
    simp only [Fintype.card_option,Fintype.card_fin]
    change SimpleGraph.diagonalRamsey (k+1)≤R at bad
    omega
  exact (diagonalRamsey_property_of_card (k+1) card C) ⟨cr,cb⟩

theorem diagonal_strict_step (k : ℕ) : SimpleGraph.diagonalRamsey k<SimpleGraph.diagonalRamsey (k+1) :=by
  rcases k with _|k
  · exact (index_le_guaranteed.mp (Nat.zero_le (guaranteed 0))).trans_lt
      (Nat.zero_lt_one.trans_le (le_diagonalRamsey 1))
  · rcases k with _|k
    · change SimpleGraph.diagonalRamsey 1<SimpleGraph.diagonalRamsey 2
      have upper : SimpleGraph.diagonalRamsey 1≤1:=by
        by_contra! bad
        obtain ⟨G,red,_⟩:=exists_ramseyFree_of_lt (k:=1) (l:=1) bad
        exact red {0} (SimpleGraph.isNClique_one.2 ⟨0,rfl⟩)
      have p:=le_diagonalRamsey 2
      omega
    · exact clone_for_strict_step (by omega)

theorem guaranteed_at_threshold (k : ℕ) : guaranteed (SimpleGraph.diagonalRamsey k)=k :=by
  apply le_antisymm _ (index_le_guaranteed.mpr le_rfl)
  by_contra! too
  have a:=(index_le_guaranteed (k:=k+1) (N:=SimpleGraph.diagonalRamsey k)).mp too
  exact (Nat.not_lt_of_ge a) (diagonal_strict_step k)

theorem guaranteed_before_threshold {k : ℕ} (positive : 0<k) :
    guaranteed (SimpleGraph.diagonalRamsey k-1)=k-1 :=by
  let R:=SimpleGraph.diagonalRamsey k
  have rp : 0<R:=positive.trans_le (le_diagonalRamsey k)
  have gap:=diagonal_strict_step (k-1)
  rw [show k-1+1=k by omega] at gap
  have left : k-1≤guaranteed (R-1):=index_le_guaranteed.mpr (by change SimpleGraph.diagonalRamsey (k-1)≤R-1;omega)
  have right : guaranteed (R-1)<k:=by
    by_contra! no
    have z : R≤R-1:=index_le_guaranteed.mp no
    omega
  exact Nat.le_antisymm (show guaranteed (R-1)≤k-1 by omega) left

/-- Every original Ramsey root reappears at its exact inverse threshold,
not just up to asymptotic error. -/
theorem exact_inverse_root_section (k : ℕ) :
    inverseRoot (SimpleGraph.diagonalRamsey k)=normalizedRoot k :=by
  simp only [inverseRoot,guaranteed_at_threshold,normalizedRoot]

theorem original_cluster_in_inverse {x : ℝ} (cluster : MapClusterPt x atTop normalizedRoot) :
    MapClusterPt x atTop inverseRoot :=by
  apply MapClusterPt.of_comp diagonal_tendsto
  have exact_section : inverseRoot ∘ SimpleGraph.diagonalRamsey=normalizedRoot:=funext exact_inverse_root_section
  rwa [exact_section]

end Erdos77Inverse

#print axioms Erdos77Inverse.diagonal_strict_step
#print axioms Erdos77Inverse.guaranteed_at_threshold
#print axioms Erdos77Inverse.guaranteed_before_threshold
#print axioms Erdos77Inverse.exact_inverse_root_section
#print axioms Erdos77Inverse.original_cluster_in_inverse
