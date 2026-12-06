import RamseyRowCollisionNative
import RamseyRowCollisionSlack

namespace Erdos77RowBalls

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One vertex below conference equality, a linear-sized family of actual
graph rows shatters q coordinates once 32·4^q·(q+1)^2≤N. This permits degree
imbalance and does not assume the graph is strongly regular. -/
theorem near_conference_vc_half_log (G : SimpleGraph V) [DecidableRel G.Adj]
    {k B q : ℕ} (hk : 2≤k) (bp : 0<B) (cap : B=SimpleGraph.classicalRamsey (k-2) k)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) (order : Fintype.card V=4*B)
    (size : 2*(4*((2:ℕ)^q)*(q+1))^2≤Fintype.card V) :
    ∃S : Finset V,2*Fintype.card V≤3*S.card ∧ q≤(S.image (fun v => (G.neighborFinset v : Finset _))).vcDim := by
  let N:=Fintype.card V
  have np : 0<N:=by dsimp only [N];omega
  obtain ⟨L,window,budget,big⟩:=sqrt_window_for_rows size
  obtain ⟨S,cost,sep⟩:=avoider_separated_core G L hk bp cap red blue
  have orderZ : (Fintype.card V : ℤ)=4*(B : ℤ):=by exact_mod_cast order
  have gap : 4*(B : ℤ)+1-(Fintype.card V : ℤ)=1:=by omega
  have cut : (Fintype.card V : ℤ)-1=(((N-1 : ℕ):ℤ)):=by
    rw [Nat.cast_sub np,Nat.cast_one]
  rw [gap,mul_one,cut] at cost
  have costN : 3*((N-S.card)*(L+1)^2)≤N*(N-1) := by exact_mod_cast cost
  have enough : 3*(N-S.card)<N := by
    by_contra! failed
    have m:=Nat.mul_le_mul_right N failed
    have paid:=Nat.mul_le_mul_left (3*(N-S.card)) window
    have strict:=Nat.mul_lt_mul_of_pos_left (show N-1<N by omega) np
    change 3*(N-S.card)*N≤3*(N-S.card)*(L+1)^2 at paid
    nlinarith only [costN,paid,m,strict]
  have sub : S.card≤N:=Finset.card_le_univ S
  have many : 2*N≤3*S.card:=by omega
  let D:=N-1-(2*B+L)
  refine ⟨S,many,collision_vc_lower G S q D (Finset.card_pos.mp (by omega)) ?_ ?_⟩
  · intro u hu v hv ne
    have h:=sep u hu v hv ne
    change N-1≤externalDistance G u v+2*B+L at h
    dsimp only [D]
    omega
  · apply slack_collision_room (a:=2*(L+1)) np
    · change 2*(N-(N-1-(2*B+L)))≤N+2*(L+1)
      change N=4*B at order
      omega
    · change 4*((2:ℕ)^q)^2≤N at big
      omega
    · nlinarith only [budget]

end Erdos77RowBalls

#print axioms Erdos77RowBalls.near_conference_vc_half_log
