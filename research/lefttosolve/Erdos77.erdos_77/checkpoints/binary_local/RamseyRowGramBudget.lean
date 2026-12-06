import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos77RowBalls

/-- Nonnegative Taylor remainder coefficient at one, uniformly in q. -/
theorem linear_le_two_pow_real (q : ℕ) : (q:ℝ)+1≤2^q := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    rw [pow_succ,Nat.cast_succ]
    have p : 0≤(q:ℝ):=by positivity
    linarith

/-- For every allowed signed row correlation, bound its binomial moment
using only its first and second powers. The second-order coefficient is
2^q−q−1, with no additional factor of q or q². -/
theorem quadratic_binomial_majorant (q : ℕ) {x : ℝ} (lo : -1≤x) (hi : x≤1) :
    (1+x)^q≤1+(q:ℝ)*x+((2:ℝ)^q-1-q)*x^2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have coef : 0≤(2:ℝ)^q-1-q:=by linarith [linear_le_two_pow_real q]
    have step:=mul_le_mul_of_nonneg_right ih (show 0≤1+x by linarith)
    have cube : x^2*x≤x^2:=by nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hi)]
    have er:=mul_le_mul_of_nonneg_left cube coef
    rw [pow_succ (1+x),pow_succ (2:ℝ),Nat.cast_succ]
    nlinarith only [step,er]

/-- From a full signed Gram first-moment bound C₁ N and second-moment
bound C₂ N, the normalized q-coordinate collision test succeeds whenever
N≥(C₁+C₂+1)·4^q. The index set contains all ordered vertex pairs. -/
theorem normalized_gram_room {I : Type*} [Fintype I] (x : I → ℝ)
    (N C₁ C₂ q : ℕ) (np : 0<N) (pairs : Fintype.card I=N^2)
    (lo : ∀i,-1≤x i) (hi : ∀i,x i≤1)
    (mean : ∑i,x i≤(C₁:ℝ)*N) (energy : ∑i,(x i)^2≤(C₂:ℝ)*N)
    (room : (C₁+C₂+1)*((2:ℕ)^q)^2≤N) :
    ((2:ℝ)^q-1)*(∑i,(1+x i)^q)<(2:ℝ)^q*(N:ℝ)^2 := by
  let M:=(2:ℝ)^q
  have lower:=linear_le_two_pow_real q
  change (q:ℝ)+1≤M at lower
  have qpos : 0≤(q:ℝ):=by positivity
  have npR : 0<(N:ℝ):=by exact_mod_cast np
  have coef : 0≤M-1-q:=by linarith
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>quadratic_binomial_majorant q (lo i) (hi i))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_one,←Finset.mul_sum,pairs,Nat.cast_pow] at h
  have lin:=mul_le_mul_of_nonneg_left mean qpos
  have quad:=mul_le_mul_of_nonneg_left energy coef
  have c₁p : 0≤(C₁:ℝ)*N:=by positivity
  have c₂p : 0≤(C₂:ℝ)*N:=by positivity
  have lm:=mul_le_mul_of_nonneg_right (show (q:ℝ)≤M by linarith) c₁p
  have qm:=mul_le_mul_of_nonneg_right (show M-1-q≤M by linarith) c₂p
  have total : (∑i,(1+x i)^q)≤(N:ℝ)^2+((C₁:ℝ)+C₂)*M*N:=by
    change (∑i,(1+x i)^q)≤(N:ℝ)^2+(q:ℝ)*(∑i,x i)+(M-1-q)*(∑i,(x i)^2) at h
    nlinarith only [h,lin,quad,lm,qm]
  have size : ((C₁:ℝ)+C₂+1)*M^2≤N:=by
    dsimp only [M]
    exact_mod_cast room
  have mp : 0<M:=by dsimp only [M];positivity
  have cp : 0≤((C₁:ℝ)+C₂)*M:=by positivity
  have gain : ((C₁:ℝ)+C₂)*M*(M-1)<N := by
    nlinarith only [size,cp,sq_pos_of_pos mp]
  have strict:=mul_pos (sub_pos.mpr gain) npR
  have scaled:=mul_le_mul_of_nonneg_left total (show 0≤M-1 by linarith)
  change (M-1)*(∑i,(1+x i)^q)<M*(N:ℝ)^2
  nlinarith only [strict,scaled]

end Erdos77RowBalls

#print axioms Erdos77RowBalls.linear_le_two_pow_real
#print axioms Erdos77RowBalls.quadratic_binomial_majorant
#print axioms Erdos77RowBalls.normalized_gram_room
