import RamseyRowBallDegree
import RamseyGridBinomial
import ErdosCellFirstMoment
import Mathlib.Data.Nat.Choose.Sum

namespace Erdos77RowBalls

/-- One nonnegative term of the integer binomial theorem. -/
theorem weighted_choose_term (q n r : ℕ) (fit : r≤n) :
    q^(n-r)*n.choose r ≤ (1+q)^n := by
  have inside : r∈Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  have term := Finset.single_le_sum (f:=fun j => (1:ℕ)^j*q^(n-j)*n.choose j)
    (fun j _ => Nat.zero_le _) inside
  have expansion : (∑i∈Finset.range (n+1),(1:ℕ)^i*q^(n-i)*n.choose i)=(1+q)^n := by
    simpa only [Nat.cast_id] using (add_pow (1:ℕ) q n).symm
  rw [expansion] at term
  simpa only [one_pow,one_mul] using term

/-- The classical Pascal upper bound at a fixed rational aspect ratio.
The packet 12^12≤32·11^11 is exact integer arithmetic. -/
theorem aspect_eleven_threshold (t : ℕ) :
    SimpleGraph.classicalRamsey (t+1) (11*t+1) ≤ 2^(5*t) := by
  have term := weighted_choose_term 11 (12*t) t (by omega)
  rw [show 12*t-t=11*t by omega] at term
  have first : (11:ℕ)^(11*t)*(12*t).choose t ≤ (12:ℕ)^(12*t) := term
  have packet : (12:ℕ)^12 ≤ 11^11*32 := by decide
  have upper : (12:ℕ)^(12*t) ≤ 11^(11*t)*32^t := calc
    _ = (12^12)^t := pow_mul _ _ _
    _ ≤ (11^11*32)^t := Nat.pow_le_pow_left packet _
    _ = _ := by rw [mul_pow,←pow_mul]
  have cut : (12*t).choose t ≤ 32^t := by
    by_contra! bad
    exact (Nat.not_lt_of_ge (first.trans upper))
      (Nat.mul_lt_mul_of_pos_left bad (show 0<(11:ℕ)^(11*t) from Nat.pow_pos (by decide)))
  have bound := Erdos77Rules.classicalRamsey_choose t (11*t)
  rw [show t+11*t=12*t by omega] at bound
  exact (bound.trans cut).trans_eq (by change ((2:ℕ)^5)^t=2^(5*t);rw [pow_mul])

/-- On the diagonal levels k=11t+1, every majority-color neighborhood of
every vertex of a critical graph has at most (10t−2)(D+1) same-color
neighbors whose adjacency rows differ from the center at ≤D exterior
coordinates, whenever 4(10t−1)(D+1) is at most the punctured order. -/
theorem majority_profile_bound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) {t D : ℕ} (large : 5≤t)
    (critical : SimpleGraph.diagonalRamsey (11*t+1)≤Fintype.card V+1)
    (red : G.CliqueFree (11*t+1)) (blue : Gᶜ.CliqueFree (11*t+1))
    (majority : Fintype.card V≤2*G.degree v+1)
    (radius : 4*((10*t-1)*(D+1))≤Fintype.card V-1) :
    (nearNeighbors G v D).card ≤ (10*t-2)*(D+1) := by
  have boom := Erdos77FirstMoment.two_pow_lt_diagonalRamsey (5*t+2) (11*t+1) (by omega) (by omega)
  have big : 4*2^(5*t)≤Fintype.card V := by
    have eqn : (2:ℕ)^(5*t+2)=4*2^(5*t) := calc
      _ = 2^(5*t)*2^2 := pow_add _ _ _
      _ = _ := Nat.mul_comm _ _
    rw [eqn] at boom
    omega
  rcases near_degree_dichotomy G v (D:=D) (s:=10*t-2) (by omega) red blue with yes|no
  · exact yes
  · rw [show 10*t-2+1=10*t-1 by omega,show 11*t+1-(10*t-2+2)=t+1 by omega] at no
    have small := aspect_eleven_threshold t
    have positive : 0<(2:ℕ)^(5*t):=Nat.pow_pos (by decide)
    have cut : SimpleGraph.classicalRamsey (t+1) (11*t+1)-1<2^(5*t):=by omega
    have guard:=no.trans_lt (Nat.add_lt_add_left cut ((10*t-1)*(D+1)))
    have nonempty := G.degree_lt_card_verts v
    omega

/-- At every vertex of every critical graph of the given order, the stated
profile restriction occurs in a color which holds at least half its edges. -/
theorem some_majority_profile_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {t D : ℕ} (large : 5≤t)
    (critical : SimpleGraph.diagonalRamsey (11*t+1)≤Fintype.card V+1)
    (red : G.CliqueFree (11*t+1)) (blue : Gᶜ.CliqueFree (11*t+1))
    (radius : 4*((10*t-1)*(D+1))≤Fintype.card V-1) :
    (Fintype.card V≤2*G.degree v+1 ∧ (nearNeighbors G v D).card≤(10*t-2)*(D+1)) ∨
    (Fintype.card V≤2*Gᶜ.degree v+1 ∧ (nearNeighbors Gᶜ v D).card≤(10*t-2)*(D+1)) := by
  by_cases redMajor : Fintype.card V≤2*G.degree v+1
  · exact Or.inl ⟨redMajor,majority_profile_bound G v large critical red blue redMajor radius⟩
  · have blueMajor : Fintype.card V≤2*Gᶜ.degree v+1 := by
      rw [G.degree_compl]
      omega
    exact Or.inr ⟨blueMajor,majority_profile_bound Gᶜ v large critical blue
      (by simpa only [compl_compl] using red) blueMajor radius⟩

end Erdos77RowBalls

#print axioms Erdos77RowBalls.weighted_choose_term
#print axioms Erdos77RowBalls.aspect_eleven_threshold
#print axioms Erdos77RowBalls.majority_profile_bound
#print axioms Erdos77RowBalls.some_majority_profile_bound
