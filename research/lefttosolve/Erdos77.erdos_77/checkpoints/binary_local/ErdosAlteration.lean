import ErdosRamseyModel
import ErdosFirstMomentSharp
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp

namespace Erdos77Model

open Filter Erdos77FirstMoment

/-- Delete one vertex from each monochromatic k-set. Rounding at the
two integer endpoints costs less than two vertices. This is the
classical alteration improvement to Erdős's first-moment estimate. -/
theorem alteration_linear (k : ℕ) (hk : 2≤k) :
    ((k:ℝ)/Real.exp 1-2)*(Real.sqrt 2)^k-2<(SimpleGraph.diagonalRamsey k:ℝ) := by
  let e:=Real.exp 1
  let q:=Real.sqrt 2
  let Q:=q^k
  let A:ℝ:=(k:ℝ)/e*Q
  let n:=⌊A⌋₊
  let u:=⌈2*Q⌉₊
  have ep:0<e:=Real.exp_pos _
  have qp:0<q:=by dsimp [q];positivity
  have Qp:0<Q:=pow_pos qp k
  have Ap:0≤A:=mul_nonneg (div_nonneg (Nat.cast_nonneg _) ep.le) Qp.le
  have nle:(n:ℝ)≤(k:ℝ)/e*Q:=Nat.floor_le Ap
  have ule:2*Q≤(u:ℝ):=Nat.le_ceil _
  have fp : (0:ℝ)<k.factorial := by exact_mod_cast Nat.factorial_pos k
  have ff : ((k:ℝ)/e)^k≤(k.factorial:ℝ) := by
    rw [div_pow]
    apply (div_le_iff₀ (pow_pos ep _)).mpr
    simpa only [mul_comm (k.factorial:ℝ)] using exp_factorial_power k
  have Qcount : Q^k=Q*2^(k.choose 2) := sqrt_two_square_index k
  have count : (n.choose k:ℝ)≤Q*2^(k.choose 2) := by
    apply (Nat.choose_le_pow_div k n).trans
    apply (div_le_iff₀ fp).mpr
    calc
      (n:ℝ)^k≤((k:ℝ)/e*Q)^k := pow_le_pow_left₀ (Nat.cast_nonneg _) nle k
      _ = ((k:ℝ)/e)^k*(Q*2^(k.choose 2)) := by rw [mul_pow,Qcount]
      _ ≤ (k.factorial:ℝ)*(Q*2^(k.choose 2)) := mul_le_mul_of_nonneg_right ff (by positivity)
      _ = (Q*2^(k.choose 2))*(k.factorial:ℝ) := mul_comm _ _
  have budgetR : (2:ℝ)*(n.choose k:ℝ)≤(u:ℝ)*(2:ℝ)^(k.choose 2) :=
    calc
      2*(n.choose k:ℝ)≤2*(Q*2^(k.choose 2)) := mul_le_mul_of_nonneg_left count (by norm_num)
      _ = (2*Q)*2^(k.choose 2) := by ring
      _ ≤ (u:ℝ)*2^(k.choose 2) := mul_le_mul_of_nonneg_right ule (by positivity)
  have budget : 2*n.choose k≤u*2^(k.choose 2) := by exact_mod_cast budgetR
  have nbound : n<SimpleGraph.diagonalRamsey k+u := by
    by_cases cut:u≤n
    · have rem:n-(n-u)=u:=by omega
      have altered:=alteration (n-u) n k hk (Nat.sub_le _ _) (by rwa [rem])
      omega
    · have lower:=Erdos77Bounds.le_diagonalRamsey k
      omega
  have ncast : (n:ℝ)<(SimpleGraph.diagonalRamsey k:ℝ)+(u:ℝ) := by exact_mod_cast nbound
  have lo : (k:ℝ)/e*Q<(n:ℝ)+1 := Nat.lt_floor_add_one A
  have hi : (u:ℝ)<2*Q+1 := Nat.ceil_lt_add_one (by positivity : 0≤2*Q)
  change ((k:ℝ)/e-2)*Q-2<(SimpleGraph.diagonalRamsey k:ℝ)
  linarith

/-- Every constant below 1/e in front of k·(sqrt 2)^k is eventually
achieved by the alteration bound, stated without an unknown upper
bound on the normalized ratio. -/
theorem alteration_eventual_prefactor (c : ℝ) (hc : c<1) :
    ∀ᶠ k : ℕ in atTop,c*((k:ℝ)*(Real.sqrt 2)^k)<(SimpleGraph.diagonalRamsey k:ℝ)*Real.exp 1 := by
  let e:=Real.exp 1
  have ep : 0<e:=Real.exp_pos _
  have cp : 0<1-c:=by linarith
  obtain ⟨N,large⟩:=exists_nat_gt (4*e/(1-c))
  filter_upwards [eventually_ge_atTop (max 2 N)] with k hk
  have two : 2≤k:=(le_max_left _ _).trans hk
  have cast : (N:ℝ)≤k:=by exact_mod_cast (le_max_right 2 N).trans hk
  have big : 4*e≤(k:ℝ)*(1-c) := (div_le_iff₀ cp).mp (large.le.trans cast)
  let Q:=(Real.sqrt 2)^k
  have Q1 : 1≤Q:=one_le_pow₀ (Real.one_le_sqrt.mpr (by norm_num))
  have lower : ((k:ℝ)/e-4)*Q<(SimpleGraph.diagonalRamsey k:ℝ) := by
    have finite:=alteration_linear k two
    change ((k:ℝ)/e-2)*Q-2<(SimpleGraph.diagonalRamsey k:ℝ) at finite
    linarith
  have ck : c*(k:ℝ)≤k-4*e := by linarith
  calc
    c*((k:ℝ)*Q)=(c*k)*Q := by ring
    _ ≤ ((k:ℝ)-4*e)*Q := mul_le_mul_of_nonneg_right ck (by linarith)
    _ = (((k:ℝ)/e-4)*Q)*e := by field_simp [ep.ne'] <;> ring
    _ < (SimpleGraph.diagonalRamsey k:ℝ)*e := mul_lt_mul_of_pos_right lower ep

end Erdos77Model

#print axioms Erdos77Model.alteration_linear
#print axioms Erdos77Model.alteration_eventual_prefactor
