import RamseyRowBallPacking
import ErdosCellFirstMoment

namespace Erdos77RowBalls

/-- Erdős's classical first moment and the finite row-packing result, at the
actual off-by-one critical order of FormalConjectures' Ramsey number. -/
theorem critical_exponential_packing {X : Type*} [Fintype X] (A : SimpleGraph X) {m t D : ℕ}
    (pos : 0<t) (level : 4*t≤m) (small : 1+m*(D+1)≤2^t)
    (critical : SimpleGraph.diagonalRamsey (m+2)≤Fintype.card X+1)
    (red : A.CliqueFree (m+2)) (blue : Aᶜ.CliqueFree (m+2)) :
    ∃S : Finset X,(farRows A D).IsClique S ∧ 2^t≤S.card:=by
  have first:=Erdos77FirstMoment.two_pow_lt_diagonalRamsey (2*t) (m+2) (by omega) (by omega)
  have scale : (2^t)*(2^t)=2^(2*t):=by rw [←pow_add];congr 1;omega
  have order : (2^t)*(2^t)≤Fintype.card X:=by rw [scale];omega
  apply square_scale_packing A D (2^t) (a:=m) (b:=m) (by simpa only [max_self] using (show 2≤m by omega)) red blue
  · simpa only [max_self] using small
  · exact order

/-- At the explicit growing levels k=4t+2, t≥5, every critical graph
has 2^t mutually separated adjacency rows. The number of differing outside
coordinates per pair is at least floor((2^t−1)/(4t)). -/
theorem critical_explicit_radius {X : Type*} [Fintype X] (A : SimpleGraph X) {t : ℕ}
    (large : 5≤t) (critical : SimpleGraph.diagonalRamsey (4*t+2)≤Fintype.card X+1)
    (red : A.CliqueFree (4*t+2)) (blue : Aᶜ.CliqueFree (4*t+2)) :
    ∃S : Finset X,(farRows A ((2^t-1)/(4*t)-1)).IsClique S ∧ 2^t≤S.card:=by
  have grows : ∀j : ℕ,5≤j→4*j+1≤2^j:=by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ]
      omega
  have size:=grows t large
  have positive : 0<(2^t-1)/(4*t):=Nat.div_pos (by omega) (by omega)
  have cap :=Nat.div_mul_le_self (2^t-1) (4*t)
  apply critical_exponential_packing A (by omega) (Nat.le_refl _) _ critical red blue
  rw [Nat.sub_add_cancel positive,Nat.mul_comm (4*t)]
  omega

end Erdos77RowBalls

#print axioms Erdos77RowBalls.critical_exponential_packing
#print axioms Erdos77RowBalls.critical_explicit_radius
