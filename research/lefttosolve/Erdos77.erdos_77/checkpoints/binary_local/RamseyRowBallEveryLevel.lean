import RamseyRowBallScale
import Mathlib.Tactic.IntervalCases

namespace Erdos77RowBalls

/-- The ten possible remainders in an arbitrary level are absorbed uniformly
by the integer binomial weight 10. -/
theorem all_level_residual_upper (t j : ℕ) (rem : j≤9) :
    SimpleGraph.classicalRamsey (t+1) (10*t+j+1) ≤ 3*29^t := by
  have term := weighted_choose_term 10 (11*t+j) t (by omega)
  rw [show 11*t+j-t=10*t+j by omega] at term
  have first : (10:ℕ)^(10*t+j)*(11*t+j).choose t ≤ (11:ℕ)^(11*t+j) := term
  have whole : (11:ℕ)^(11*t) ≤ 10^(10*t)*29^t := calc
    _ = (11^11)^t := pow_mul _ _ _
    _ ≤ (10^10*29)^t := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [mul_pow,←pow_mul]
  have tail : (11:ℕ)^j≤3*10^j := by interval_cases j <;> decide
  have bound : (11:ℕ)^(11*t+j)≤10^(10*t+j)*(3*29^t) := calc
    _ = 11^(11*t)*11^j := pow_add _ _ _
    _ ≤ (10^(10*t)*29^t)*(3*10^j) := Nat.mul_le_mul whole tail
    _ = _ := by rw [pow_add];ring
  have cut : (11*t+j).choose t ≤ 3*29^t := by
    by_contra! bad
    exact (Nat.not_lt_of_ge (first.trans bound))
      (Nat.mul_lt_mul_of_pos_left bad (Nat.pow_pos (by decide)))
  have classicalBound := Erdos77Rules.classicalRamsey_choose t (10*t+j)
  rw [show t+(10*t+j)=11*t+j by omega] at classicalBound
  exact classicalBound.trans cut

private theorem exponential_slack (t : ℕ) (large : 33≤t) : 24*29^t≤32^t := by
  induction t,large using Nat.le_induction with
  | base => decide
  | succ t _ ih =>
    rw [pow_succ,pow_succ,←Nat.mul_assoc]
    exact Nat.mul_le_mul ih (by decide)

/-- At every sufficiently large k, t=floor((k−1)/10) can be subtracted from
the ordinary (k−2) coefficient for every majority-color neighborhood of every
critical graph. The profile radius is measured outside the two endpoints. -/
theorem majority_profile_every_level {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) {k D : ℕ} (large : 331≤k)
    (critical : SimpleGraph.diagonalRamsey k≤Fintype.card V+1)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (majority : Fintype.card V≤2*G.degree v+1)
    (radius : 4*((k-(k-1)/10-2)*(D+1))≤Fintype.card V-1) :
    (nearNeighbors G v D).card ≤ (k-(k-1)/10-3)*(D+1) := by
  let t := (k-1)/10
  let j := (k-1)%10
  have dec : k=10*t+j+1 := by dsimp [t,j];omega
  have big : 33≤t := by dsimp [t];omega
  have rem : j≤9 := by dsimp [j];omega
  have residual : SimpleGraph.classicalRamsey (t+1) k≤3*29^t := by
    rw [dec]
    exact all_level_residual_upper t j rem
  have first := Erdos77FirstMoment.two_pow_lt_diagonalRamsey (5*t-1) k (by omega) (by omega)
  have dyadic : (32:ℕ)^t=2*2^(5*t-1) := calc
    _ = 2^(5*t) := (pow_mul (2:ℕ) 5 t).symm
    _ = 2^(5*t-1+1) := congrArg (fun n : ℕ => 2^n) (by omega)
    _ = _ := by rw [pow_succ,Nat.mul_comm]
  have slack := exponential_slack t big
  rw [dyadic] at slack
  have gap : 4*(3*29^t)≤Fintype.card V := by omega
  change 4*((k-t-2)*(D+1))≤Fintype.card V-1 at radius
  change (nearNeighbors G v D).card ≤ (k-t-3)*(D+1)
  rcases near_degree_dichotomy G v (D:=D) (s:=k-t-3) (by omega) red blue with yes|no
  · exact yes
  · rw [show k-t-3+1=k-t-2 by omega,show k-(k-t-3+2)=t+1 by omega] at no
    have positive : 0<(29:ℕ)^t := Nat.pow_pos (by decide)
    have cut : SimpleGraph.classicalRamsey (t+1) k-1<3*29^t := by omega
    have guard := no.trans_lt (Nat.add_lt_add_left cut ((k-t-2)*(D+1)))
    have nonempty := G.degree_lt_card_verts v
    omega

end Erdos77RowBalls

#print axioms Erdos77RowBalls.all_level_residual_upper
#print axioms Erdos77RowBalls.majority_profile_every_level
