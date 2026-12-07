import TraceGalois
import Mathlib

namespace Erdos132.TraceGalois
open Polynomial Finset
open scoped Classical

private noncomputable def block {K : Type*} [Field K] (c u v : K) : K[X] :=
  C v+X*C c+X^2*C u

/-- Clearing x^k in the two-term Dickson recurrence. -/
noncomputable def compressed {K : Type*} [Field K] (c u v : K) : ℕ→K[X]
  | 0 => 2
  | 1 => block c u v
  | n+2 => block c u v*compressed c u v (n+1)-X^2*compressed c u v n

private theorem block_degree {K : Type*} [Field K] (c u v : K) : (block c u v).natDegree≤2 := by
  unfold block
  compute_degree

private theorem degrees {K : Type*} [Field K] (c u v : K) :
    ∀n,(compressed c u v n).natDegree≤2*n
  | 0 => by simp [compressed]
  | 1 => by simpa [compressed] using block_degree c u v
  | n+2 => by
    rw [compressed]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      have h := Nat.add_le_add (block_degree c u v) (degrees c u v (n+1))
      omega
    · apply natDegree_mul_le.trans
      have p : ((X : K[X])^2).natDegree=2 := by simp
      have h := degrees c u v n
      omega

/-- The low two coefficients survive homogenization. The exceptional
initial constant 2 has been removed by indexing this result with n+1. -/
theorem low_coefficients {K : Type*} [Field K] (c u v : K) (n : ℕ) :
    (compressed c u v (n+1)).coeff 0=v^(n+1) ∧
    (compressed c u v (n+1)).coeff 1=((n+1 : ℕ) : K)*c*v^n := by
  induction n with
  | zero => simp [compressed,block,coeff_X_pow_mul']
  | succ n ih =>
    rw [show n+1+1=n+2 by omega,compressed]
    simp only [block,add_mul,mul_assoc,coeff_sub,coeff_add,coeff_C_mul,coeff_X_mul_zero,
      coeff_X_pow_mul',coeff_X_mul] 
    constructor
    · simpa [ih.1,pow_succ,mul_comm]
    · simp [ih.1,ih.2,pow_succ]
      <;> push_cast
      <;> ring

private theorem trace_recurrence {K : Type*} [Field K] (y : K) (nz : y≠0) (n : ℕ) :
    tr y*(y^(n+1)+(y⁻¹)^(n+1))-(y^n+(y⁻¹)^n)=y^(n+2)+(y⁻¹)^(n+2) := by
  simp only [tr,pow_succ]
  field_simp [nz]
  <;> ring

private theorem values {K : Type*} [Field K] {c u v x y : K} (xn : x≠0) (yn : y≠0)
    (hit : tr y=c+u*x+v/x) :
    ∀n,(compressed c u v n).eval x=x^n*(y^n+(y⁻¹)^n)
  | 0 => by simp [compressed] <;> ring
  | 1 => by
    simp only [compressed,block,eval_add,eval_mul,eval_C,eval_X,eval_pow,pow_one]
    change v+x*c+x^2*u=x*tr y
    rw [hit]
    field_simp [xn]
    <;> ring
  | n+2 => by
    rw [compressed,eval_sub,eval_mul,eval_mul,eval_pow,eval_X,values xn yn hit (n+1),values xn yn hit n]
    have h : (block c u v).eval x=x*tr y := by
      simp only [block,eval_add,eval_mul,eval_C,eval_X,eval_pow,hit]
      field_simp [xn]
      <;> ring
    rw [h,←trace_recurrence y yn n]
    simp only [pow_succ]
    ring

/-- The k-th cyclotomic multiplier bounds the number of actual old-spoke
sites by 2k, using the *linear* coefficient k c v^(k−1). -/
theorem compressed_sites {m k : ℕ} [NeZero m] {K : Type*} [Field K] [NumberField K]
    (σ : K≃ₐ[ℚ]K) (action : ∀x : K,x^m=1 → σ x=x^k) (large : 2≤k)
    (c u v : K) (cn : c≠0) (vn : v≠0) (S : Finset K)
    (hits : ∀x∈S,x^m=1 ∧ ∃y : K,y^m=1 ∧ tr y=c+u*x+v/x) : S.card≤2*k := by
  classical
  let Q : K[X] := compressed c u v k-(C (σ v)+X^k*C (σ c)+X^(2*k)*C (σ u))
  have not1 : ¬k≤1 := by omega
  have not1' : ¬2*k≤1 := by omega
  obtain ⟨l,kl⟩ : ∃l : ℕ,k=l+1 := ⟨k-1,by omega⟩
  have lin : Q.coeff 1=(k:K)*c*v^l := by
    have corr : (C (σ v)+X^k*C (σ c)+X^(2*k)*C (σ u)).coeff 1=0 := by
      simp [coeff_X_pow_mul',coeff_C,not1,not1']
    rw [show Q=compressed c u v k-(C (σ v)+X^k*C (σ c)+X^(2*k)*C (σ u)) by rfl,coeff_sub]
    rw [corr,sub_zero,kl]
    exact (low_coefficients c u v l).2
  have nonzero : Q≠0 := by
    intro z
    rw [z,coeff_zero] at lin
    have kn : (k : K)≠0 := by exact_mod_cast (by omega : k≠0)
    exact mul_ne_zero (mul_ne_zero kn cn) (pow_ne_zero _ vn) lin.symm
  have degree : Q.natDegree≤2*k := by
    apply (natDegree_sub_le _ _).trans
    apply max_le (degrees c u v k)
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · simp
      · apply natDegree_mul_le.trans
        simp
        <;> omega
    · apply natDegree_mul_le.trans
      simp
  have vanish (x : K) (hx : x∈S) : Q.eval x=0 := by
    obtain ⟨xr,y,yr,hit⟩ := hits x hx
    have nz (z : K) (hz : z^m=1) : z≠0 := by
      rintro rfl
      rw [zero_pow (NeZero.ne m)] at hz
      exact zero_ne_one hz
    have law : y^k+(y⁻¹)^k=σ c+σ u*x^k+σ v/x^k := calc
      _=σ (tr y) := by simp only [tr,map_add,map_inv₀,action y yr,inv_pow]
      _=_ := by rw [hit,map_add,map_add,map_mul,map_div₀,action x xr]
    simp only [Q,eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X,values (nz _ xr) (nz _ yr) hit,law]
    rw [show 2*k=k+k by omega,pow_add]
    field_simp [nz _ xr]
    <;> ring
  by_contra! out
  exact nonzero (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q S vanish (by omega))

end Erdos132.TraceGalois
#print axioms Erdos132.TraceGalois.low_coefficients
#print axioms Erdos132.TraceGalois.compressed_sites
