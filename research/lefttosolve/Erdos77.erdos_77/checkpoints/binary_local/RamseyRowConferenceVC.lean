import RamseyRowTraceEntropy
import RamseyRowBallConferenceNative
import RamseyRowBallShatter

namespace Erdos77RowBalls

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In a native Ramsey avoider at conference equality, ordinary open
neighborhoods shatter more than m/8 vertices for the unique dyadic
window 2^(m-1)<N≤2^m, provided m≥8. -/
theorem conference_neighborhood_vc (G : SimpleGraph V) [DecidableRel G.Adj]
    {k B m : ℕ} (hk : 2≤k) (bp : 0<B) (cap : B=SimpleGraph.classicalRamsey (k-2) k)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) (order : Fintype.card V=4*B+1)
    (large : 8≤m) (lo : 2^(m-1)<Fintype.card V) (hi : Fintype.card V≤2^m) :
    m/8<(Finset.univ.image (fun v => (G.neighborFinset v : Finset _))).vcDim := by
  have dist (u : V) (_ : u∈Finset.univ) (v : V) (_ : v∈Finset.univ) (ne : u≠v) :
      2*B≤externalDistance G u v := (avoider_exact_distance_at_equality G hk bp cap red blue order ne).ge
  have sample : (Finset.univ : Finset V).card^2*(Fintype.card V-2*B)^(3*m)<(Fintype.card V)^(3*m) := by
    have room:=conference_sample_room bp (show 0<m by omega) (order ▸ hi)
    simpa only [Finset.card_univ,order,show 4*B+1-2*B=2*B+1 by omega] using room
  have growth:=separated_card_le_sauer G Finset.univ (2*B) (3*m)
    (Finset.univ.image (fun v => (G.neighborFinset v : Finset _))).vcDim dist sample le_rfl
  exact trace_dimension_eighth large lo (by simpa only [Finset.card_univ] using growth)

/-- The finite bound can be read directly in terms of the order, without
choosing a dyadic window. -/
theorem conference_neighborhood_vc_order (G : SimpleGraph V) [DecidableRel G.Adj]
    {k B : ℕ} (hk : 2≤k) (bp : 0<B) (cap : B=SimpleGraph.classicalRamsey (k-2) k)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) (order : Fintype.card V=4*B+1)
    (large : 129≤Fintype.card V) :
    (Nat.log 2 (Fintype.card V-1)+1)/8<(Finset.univ.image (fun v => (G.neighborFinset v : Finset _))).vcDim := by
  let n:=Fintype.card V-1
  have bound : 7≤Nat.log 2 n := Nat.le_log_of_pow_le (by decide)
    (show (2:ℕ)^7≤n by dsimp only [n];omega)
  have left:=Nat.pow_log_le_self 2 (show n≠0 by dsimp only [n];omega)
  have right:=Nat.lt_pow_succ_log_self (by decide : 1<2) n
  apply conference_neighborhood_vc G hk bp cap red blue order (m:=Nat.log 2 n+1) (by omega)
  · rw [Nat.add_sub_cancel]
    dsimp only [n] at left ⊢
    omega
  · dsimp only [n] at right ⊢
    omega

end Erdos77RowBalls

#print axioms Erdos77RowBalls.conference_neighborhood_vc
#print axioms Erdos77RowBalls.conference_neighborhood_vc_order
