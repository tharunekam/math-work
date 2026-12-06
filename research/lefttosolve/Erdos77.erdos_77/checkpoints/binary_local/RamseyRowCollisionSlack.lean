import RamseyRowCollisionRate

namespace Erdos77RowBalls

/-- Integral Bernoulli bound with an arbitrary nonnegative step size. -/
theorem scaled_power_budget (N a q : ℕ) (hq : q*a≤N) :
    (N-q*a)*(N+a)^q≤N^(q+1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have next : q*a+a≤N := by simpa only [Nat.succ_mul] using hq
    have prior:=ih (by omega)
    have parts : N-q*a=(N-(q+1)*a)+a := by rw [Nat.succ_mul];omega
    have base : (N-(q+1)*a)*(N+a)≤N*(N-q*a) := by
      rw [parts]
      have le:=Nat.mul_le_mul_right a (Nat.sub_le N ((q+1)*a))
      nlinarith only [le]
    calc
      _ = ((N-(q+1)*a)*(N+a))*(N+a)^q := by rw [pow_succ (N+a) q];ac_rfl
      _ ≤ (N*(N-q*a))*(N+a)^q := Nat.mul_le_mul_right _ base
      _ = N*((N-q*a)*(N+a)^q) := Nat.mul_assoc _ _ _
      _ ≤ N*N^(q+1) := Nat.mul_le_mul_left _ prior
      _ = _ := (Nat.mul_comm _ _).trans (pow_succ N (q+1)).symm

/-- Explicit finite collision criterion for rows whose agreement count can
exceed half of the columns. The excess costs a factor proportional to q. -/
theorem slack_collision_room {N n A a q : ℕ} (np : 0<N) (bias : 2*A≤N+a)
    (mass : 2*((2:ℕ)^q)^2≤n) (slack : 2*((2:ℕ)^q)*(q*a)≤N) :
    (2^q-1)*(N^q+(n-1)*A^q)<n*N^q := by
  let M:=(2:ℕ)^q
  let p:=q*a
  have mp : 0<M:=Nat.pow_pos (by decide)
  have mp' : 1≤M:=mp
  have big : 2*M^2≤n:=mass
  have error : 2*M*p≤N:=slack
  have npos : 0<n:=by nlinarith only [big,mp]
  have half : p+p≤N:=by
    have h:=Nat.mul_le_mul_right p mp'
    nlinarith only [h,error]
  have small : p≤N:=by omega
  have scaled : M*A^q≤(N+a)^q := by
    change (2:ℕ)^q*A^q≤(N+a)^q
    rw [←mul_pow]
    exact Nat.pow_le_pow_left bias q
  have bound : (N-p)*(M*A^q)≤N*N^q :=
    ((Nat.mul_le_mul_left (N-p) scaled).trans (scaled_power_budget N a q small)).trans_eq
      ((pow_succ N q).trans (Nat.mul_comm _ _))
  have numeric : (M-1)*(M*(N-p)+(n-1)*N)<M*n*(N-p) := by
    have erZ : 2*(M:ℤ)*p≤N:=by exact_mod_cast error
    have szZ : 2*(M:ℤ)^2≤n:=by exact_mod_cast big
    have mZ : (1:ℤ)≤M:=by exact_mod_cast mp'
    have nZ : (0:ℤ)<N:=by exact_mod_cast np
    have h₁:=mul_le_mul_of_nonneg_right erZ (Int.natCast_nonneg n)
    have h₂:=mul_le_mul_of_nonneg_right szZ (Int.natCast_nonneg N)
    have gain : (0:ℤ)<(2*(M:ℤ)-1)*N:=mul_pos (by omega) nZ
    have extra : (0:ℤ)≤(M:ℤ)*((M:ℤ)-1)*p:=
      mul_nonneg (mul_nonneg (Int.natCast_nonneg M) (by omega)) (Int.natCast_nonneg p)
    apply Int.ofNat_lt.mp
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub mp',Nat.cast_sub npos,
      Nat.cast_sub small,Nat.cast_one]
    nlinarith only [h₁,h₂,gain,extra]
  have upper : ((N-p)*M)*((M-1)*(N^q+(n-1)*A^q))≤
      ((M-1)*(M*(N-p)+(n-1)*N))*N^q := by
    have b:=Nat.mul_le_mul_left ((M-1)*(n-1)) bound
    nlinarith only [b]
  have strict:=upper.trans_lt (Nat.mul_lt_mul_of_pos_right numeric (Nat.pow_pos np))
  have result : ((N-p)*M)*((M-1)*(N^q+(n-1)*A^q))<((N-p)*M)*(n*N^q) := by
    nlinarith only [strict]
  exact Nat.lt_of_mul_lt_mul_left result

/-- A fully integral choice of the deviation cutoff. -/
theorem sqrt_window_for_rows {N q : ℕ}
    (large : 2*(4*((2:ℕ)^q)*(q+1))^2≤N) :
    ∃L : ℕ,N≤(L+1)^2 ∧ 4*((2:ℕ)^q)*q*(L+1)≤N ∧ 4*((2:ℕ)^q)^2≤N := by
  let M:=(2:ℕ)^q
  let u:=4*M*(q+1)
  have mp : 0<M:=Nat.pow_pos (by decide)
  have up : 0<u:=Nat.mul_pos (Nat.mul_pos (by decide) mp) (Nat.succ_pos _)
  have h : 2*u^2≤N:=large
  let j:=N/u
  have many : 2*u≤j:=by
    apply (Nat.le_div_iff_mul_le up).mpr
    nlinarith only [h]
  have jpos : 0<j:=by omega
  have prod : j*u≤N:=Nat.div_mul_le_self N u
  have top : N<(j+1)*u:=by
    have z:=Nat.mod_add_div N u
    have rem:=Nat.mod_lt N up
    change N%u+u*j=N at z
    nlinarith only [z,rem]
  have b : u+u≤j:=by omega
  have low:=Nat.mul_le_mul_right j b
  have uj:=Nat.mul_le_mul_left u (show 1≤j from jpos)
  have width : 4*M*q≤u:=by dsimp only [u];nlinarith
  have diag : 4*M^2≤2*u^2:=by
    have ub : 4*M≤u:=by
      dsimp only [u]
      exact (Nat.mul_one (4*M)).symm.le.trans (Nat.mul_le_mul_left (4*M) (Nat.succ_le_succ (Nat.zero_le _)))
    have sq:=Nat.pow_le_pow_left ub 2
    nlinarith only [sq]
  refine ⟨j-1,?_,?_,diag.trans h⟩
  · rw [Nat.sub_add_cancel jpos]
    nlinarith only [top,low,uj]
  · rw [Nat.sub_add_cancel jpos]
    exact (Nat.mul_le_mul_right j width).trans ((Nat.mul_comm u j).le.trans prod)

end Erdos77RowBalls

#print axioms Erdos77RowBalls.scaled_power_budget
#print axioms Erdos77RowBalls.slack_collision_room
#print axioms Erdos77RowBalls.sqrt_window_for_rows
