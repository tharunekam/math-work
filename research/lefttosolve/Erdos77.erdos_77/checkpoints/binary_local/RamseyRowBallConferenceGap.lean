import RamseyRowBallConferenceNative

namespace Erdos77RowBalls

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Write N=3B+t+1. A graph with both forbidden cliques absent then has
a single family of pairwise (t+1)-separated rows of relative size at least
t(2B+t)/(3B²). Here B is the actual second-neighborhood Ramsey threshold. -/
theorem avoider_separated_above_three (G : SimpleGraph V) [DecidableRel G.Adj]
    {k B t : ℕ} (hk : 2≤k) (bp : 0<B)
    (cap : B=SimpleGraph.classicalRamsey (k-2) k)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (order : Fintype.card V=3*B+t+1) :
    ∃S : Finset V,Fintype.card V*t*(2*B+t)≤3*B^2*S.card ∧
      ∀u∈S,∀v∈S,u≠v → t+1≤externalDistance G u v := by
  obtain ⟨S,cost,sep⟩:=avoider_separated_core G (B-1) hk bp cap red blue
  have win : B-1+1=B:=by omega
  rw [win] at cost
  have small : S.card≤Fintype.card V:=Finset.card_le_univ S
  have charge : 3*(((Fintype.card V : ℤ)-(S.card : ℤ))*(B : ℤ)^2)≤
      (Fintype.card V : ℤ)*((Fintype.card V : ℤ)-1)*(4*(B : ℤ)+1-Fintype.card V) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub small] using cost
  have oi : (Fintype.card V : ℤ)=3*(B : ℤ)+(t : ℤ)+1:=by exact_mod_cast order
  have fact : ((Fintype.card V : ℤ)-1)*(4*(B : ℤ)+1-Fintype.card V)=
      3*(B : ℤ)^2-(t : ℤ)*(2*(B : ℤ)+t) := by rw [oi];ring
  rw [mul_assoc,fact] at charge
  have result : (Fintype.card V : ℤ)*(t : ℤ)*(2*(B : ℤ)+t)≤3*(B : ℤ)^2*(S.card : ℤ) := by
    nlinarith only [charge]
  refine ⟨S,by exact_mod_cast result,?_⟩
  intro u hu v hv ne
  have h:=sep u hu v hv ne
  omega

/-- One below conference equality, at most five vertices need be removed
to leave all remaining exterior row distances at least B. -/
theorem avoider_separated_all_but_five (G : SimpleGraph V) [DecidableRel G.Adj]
    {k B : ℕ} (hk : 2≤k) (bp : 0<B)
    (cap : B=SimpleGraph.classicalRamsey (k-2) k)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (order : Fintype.card V=4*B) :
    ∃S : Finset V,Fintype.card V-S.card≤5 ∧
      ∀u∈S,∀v∈S,u≠v → B≤externalDistance G u v := by
  obtain ⟨S,cost,sep⟩:=avoider_separated_core G (B-1) hk bp cap red blue
  have win : B-1+1=B:=by omega
  rw [win] at cost
  have oi : (Fintype.card V : ℤ)=4*(B : ℤ):=by exact_mod_cast order
  have budget : (Fintype.card V : ℤ)*((Fintype.card V : ℤ)-1)*(4*(B : ℤ)+1-Fintype.card V)=
      4*(B : ℤ)*(4*(B : ℤ)-1) := by rw [oi];ring
  rw [budget] at cost
  refine ⟨S,?_,?_⟩
  · by_contra! large
    have charge:=Nat.mul_le_mul_right (B^2) (show 6≤Fintype.card V-S.card by omega)
    have six : (6:ℤ)*(B : ℤ)^2≤(((Fintype.card V-S.card)*B^2 : ℕ) : ℤ) := by
      exact_mod_cast charge
    have pos : (0:ℤ)<B:=by exact_mod_cast bp
    nlinarith only [cost,six,pos,sq_nonneg (B : ℤ)]
  · intro u hu v hv ne
    have h:=sep u hu v hv ne
    omega

end Erdos77RowBalls

#print axioms Erdos77RowBalls.avoider_separated_above_three
#print axioms Erdos77RowBalls.avoider_separated_all_but_five
