import RamseyRowBallShatteredDisjoint

namespace Erdos77RowBalls

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A shattered t-set with t>R(s,s) forces the corrected actual
off-diagonal bound after losing just one coordinate. -/
theorem shattered_one_loss_offdiag (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) {s k : ℕ} (hsk : s≤k) (large : SimpleGraph.diagonalRamsey s<T.card)
    (sh : (S.image (fun v => (G.neighborFinset v : Finset _))).Shatters T) (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) :
    2^(T.card-1-s)≤SimpleGraph.classicalRamsey (k-s) k-1 := by
  obtain ⟨a,ha,rsh,bsh⟩:=delete_one_shatters_outside G S T (Finset.card_pos.mp (by omega)) sh
  have card:=Finset.card_erase_of_mem ha
  have room : SimpleGraph.diagonalRamsey s≤(T.erase a).card := by omega
  rw [←card]
  obtain ⟨C,hC,cl⟩|⟨C,hC,cl⟩:=Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G s s (T.erase a) room
  · exact red_clique_shattered_bound G (S\T) (T.erase a) C hsk hC rsh cl red blue
  · exact red_clique_shattered_bound Gᶜ (S\T) (T.erase a) C hsk hC bsh cl blue
      (by simpa only [compl_compl] using red)

end Erdos77RowBalls

#print axioms Erdos77RowBalls.shattered_one_loss_offdiag
