import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos77RowBalls

/-- A rational binomial growth bound proved without real division. -/
theorem one_step_power_budget (N q : ℕ) (hq : q≤N) :
    (N-q)*(N+1)^q≤N^(q+1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have prior:=ih (by omega)
    have parts : N-q=(N-(q+1))+1 := by omega
    have base : (N-(q+1))*(N+1)≤N*(N-q) := by
      rw [parts]
      have le : N-(q+1)≤N:=Nat.sub_le _ _
      nlinarith only [le]
    calc
      _ = ((N-(q+1))*(N+1))*(N+1)^q := by rw [pow_succ (N+1) q];ac_rfl
      _ ≤ (N*(N-q))*(N+1)^q := Nat.mul_le_mul_right _ base
      _ = N*((N-q)*(N+1)^q) := Nat.mul_assoc _ _ _
      _ ≤ N*N^(q+1) := Nat.mul_le_mul_left _ prior
      _ = _ := (Nat.mul_comm _ _).trans (pow_succ N (q+1)).symm

private theorem index_le_binary (q : ℕ) : q≤2^q := by
  induction q with
  | zero => decide
  | succ i ih =>
    rw [pow_succ]
    have positive : 0<(2:ℕ)^i:=Nat.pow_pos (by decide)
    omega

/-- At exact conference order N=4B+1 and 2·4^q≤N, the finite
collision certificate strictly beats all projections missing a pattern. -/
theorem conference_collision_room {B q : ℕ} (bp : 0<B) (room : 2*((2:ℕ)^q)^2≤4*B+1) :
    (2^q-1)*((4*B+1)^q+(4*B)*(2*B+1)^q)<(4*B+1)^(q+1) := by
  let N:=4*B+1
  let M:=(2:ℕ)^q
  let A:=2*B+1
  have mp : 0<M:=Nat.pow_pos (by decide)
  have np : 0<N:=by dsimp [N];omega
  have qm : q≤M:=index_le_binary q
  have big : 2*M^2≤N:=room
  have qlt : q<N:=by
    have ms : M≤M^2:=by nlinarith only [Nat.mul_le_mul_left M (show 1≤M from mp)]
    omega
  have gap : 0<N-q:=by omega
  have am : M*A^q=(N+1)^q := by
    change 2^q*(2*B+1)^q=(4*B+1+1)^q
    rw [←mul_pow]
    exact congrArg (fun x : ℕ => x^q) (by omega)
  have bound : (N-q)*(M*A^q)≤N*N^q := by
    rw [am]
    exact (one_step_power_budget N q qlt.le).trans_eq
      ((pow_succ N q).trans (Nat.mul_comm _ _))
  have numeric : (M-1)*(M*(N-q)+(N-1)*N)<M*N*(N-q) := by
    have qmul:=Nat.mul_le_mul_left M qm
    have part : M*M+M*q≤N:=by nlinarith only [qmul,big]
    have partZ : (M:ℤ)*M+M*q≤N:=by exact_mod_cast part
    have prod:=mul_le_mul_of_nonneg_right partZ (Int.natCast_nonneg N)
    have mZ : (1:ℤ)≤M:=by exact_mod_cast mp
    have nZ : (0:ℤ)<N:=by exact_mod_cast np
    have gain : (0:ℤ)<(2*(M:ℤ)-1)*N:=mul_pos (by omega) nZ
    have extra : (0:ℤ)≤(M:ℤ)*((M:ℤ)-1)*q:=
      mul_nonneg (mul_nonneg (Int.natCast_nonneg M) (by omega)) (Int.natCast_nonneg q)
    apply Int.ofNat_lt.mp
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub mp,Nat.cast_sub np,
      Nat.cast_sub qlt.le,Nat.cast_one]
    nlinarith only [prod,gain,extra]
  have upper : ((N-q)*M)*((M-1)*(N^q+(N-1)*A^q))≤
      ((M-1)*(M*(N-q)+(N-1)*N))*N^q := by
    have b:=Nat.mul_le_mul_left ((M-1)*(N-1)) bound
    nlinarith only [b]
  have strict:=upper.trans_lt (Nat.mul_lt_mul_of_pos_right numeric (Nat.pow_pos np))
  have result : ((N-q)*M)*((M-1)*(N^q+(N-1)*A^q))<
      ((N-q)*M)*N^(q+1) := by
    rw [pow_succ N q]
    nlinarith only [strict]
  have decoded:=Nat.lt_of_mul_lt_mul_left result
  have off : N-1=4*B:=by rfl
  rwa [off] at decoded

end Erdos77RowBalls

#print axioms Erdos77RowBalls.one_step_power_budget
#print axioms Erdos77RowBalls.conference_collision_room
