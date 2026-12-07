import CyclotomicTraceRecurrence
import CyclotomicPowerWitness

namespace Erdos132.CyclotomicPowerBounds

open Polynomial Erdos132.CyclotomicTraceRecurrence
open scoped Polynomial

variable {F : Type*} [Field F] [CharZero F] [Algebra ℚ F]

private theorem count_roots {P : F[X]} (nonzero : P≠0) (S : Finset F)
    (annihilates : ∀x∈S,P.eval x=0) : S.card≤P.natDegree := by
  classical
  have sub : S⊆P.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nonzero).mpr (annihilates x hx))
  exact (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans P.card_roots')

theorem powered_trace {n e : ℕ} [NeZero n] (σ : F ≃ₐ[ℚ] F)
    (action : ∀x : F,x^n=1 → σ x=x^e) {x : F} (root : x^n=1) :
    σ (x+x⁻¹)=traceValue (x+x⁻¹) e := by
  have nz : x≠0 := by rintro rfl;rw [zero_pow (NeZero.ne n)] at root;exact zero_ne_one root
  rw [map_add,map_inv₀,action x root,trace_power x nz]

/-- e bounds the number of common trace values for two banks at unequal intercepts. -/
theorem affine {e : ℕ} (large : 2≤e) (σ : F ≃ₐ[ℚ] F)
    {a b : F} (ha : a≠0) (hb : b≠0) (S : Finset F)
    (laws : ∀x∈S,σ x=traceValue x e ∧ σ (a+b*x)=traceValue (a+b*x) e) :
    S.card≤e := by
  classical
  obtain ⟨n,rfl⟩ : ∃n : ℕ,e=n+2 := ⟨e-2,by omega⟩
  let u := walk (line a b) 1 (n+2)
  let w := walk (line (0:F) 1) 1 (n+2)
  let P : F[X] := u-(C (σ a)+C (σ b)*w)
  have nonzero : P≠0 := by
    intro z
    have eq := congrArg (fun p : F[X] => p.coeff (n+1)) z
    change (u-(C (σ a)+C (σ b)*w)).coeff (n+1)=0 at eq
    have lu : u.coeff (n+1)=((n+2:ℕ):F)*a*b^(n+1) := (line_coeff a b (n+1)).2
    have lw : w.coeff (n+1)=0 := by simpa only [mul_zero,zero_mul] using (line_coeff (0:F) 1 (n+1)).2
    have ca : (C (σ a)).coeff (n+1)=0 := by simp
    simp only [coeff_sub,coeff_add,coeff_C_mul,ca,lu,lw,mul_zero,add_zero,sub_zero] at eq
    have nat : ((n+2:ℕ):F)≠0 := by exact_mod_cast (by omega : n+2≠0)
    exact (mul_ne_zero (mul_ne_zero nat ha) (pow_ne_zero _ hb)) eq
  have degree : P.natDegree≤n+2 := by
    refine (natDegree_sub_le _ _).trans (max_le (line_bound _ _ _) ?_)
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_mul_le.trans (by simpa using line_bound (0:F) 1 (n+2))
  apply (count_roots nonzero S ?_).trans degree
  intro x hx
  obtain ⟨base,affine⟩ := laws x hx
  rw [map_add,map_mul,base] at affine
  change (walk (line a b) 1 (n+2)-(C (σ a)+C (σ b)*walk (line (0:F) 1) 1 (n+2))).eval x=0
  simp only [eval_sub,eval_add,eval_C,eval_mul,line_eval,zero_add,one_mul]
  exact sub_eq_zero.mpr affine.symm

/-- 2e bounds the number of matching old-chord sites at an arbitrary nonunit observer. -/
theorem laurent {n e : ℕ} [NeZero n] (large : 2≤e) (σ : F ≃ₐ[ℚ] F)
    (action : ∀x : F,x^n=1 → σ x=x^e) {a b c : F} (ha : a≠0) (hc : c≠0)
    (S : Finset F) (roots : ∀x∈S,x^n=1)
    (matches : ∀x∈S,∃y : F,y^n=1 ∧ a+b*x+c/x=y+y⁻¹) : S.card≤2*e := by
  classical
  obtain ⟨k,rfl⟩ : ∃k : ℕ,e=k+2 := ⟨e-2,by omega⟩
  let u := walk (conic a b c) (X^2) (k+2)
  let w : F[X] := C (σ c)+C (σ a)*X^(k+2)+C (σ b)*X^(2*(k+2))
  let P := u-w
  have nonzero : P≠0 := by
    intro z
    have r := congrArg (fun p : F[X] => p.coeff 1) z
    have h0 : k+2≠1 := by omega
    have h1 : 2*(k+2)≠1 := by omega
    have small : w.coeff 1=0 := by
      simp [w,coeff_add,coeff_C_mul_X_pow,h0,h1,Ne.symm h0,Ne.symm h1]
    have lc : u.coeff 1=((k+2:ℕ):F)*a*c^(k+1) := (conic_coeff a b c (k+1)).2
    change (u-w).coeff 1=0 at r
    rw [coeff_sub,small,sub_zero,lc] at r
    have nat : ((k+2:ℕ):F)≠0 := by exact_mod_cast (by omega : k+2≠0)
    exact (mul_ne_zero (mul_ne_zero nat ha) (pow_ne_zero _ hc)) r
  have degree : P.natDegree≤2*(k+2) := by
    refine (natDegree_sub_le _ _).trans (max_le (conic_bound _ _ _ _) ?_)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    have n0 : 0≠j := by omega
    have n1 : k+2≠j := by omega
    have n2 : 2*(k+2)≠j := by omega
    simp [w,coeff_add,coeff_C,coeff_C_mul_X_pow,n0,n1,n2,Ne.symm n0,Ne.symm n1,Ne.symm n2]
  apply (count_roots nonzero S ?_).trans degree
  intro x hx
  have xn : x≠0 := by
    intro z
    have same := roots x hx
    rw [z,zero_pow (NeZero.ne n)] at same
    exact zero_ne_one same
  obtain ⟨y,yr,agreement⟩ := matches x hx
  have eq := congrArg σ agreement
  rw [powered_trace σ action yr,←agreement] at eq
  simp only [map_add,map_mul,map_div₀,action x (roots x hx)] at eq
  change (walk (conic a b c) (X^2) (k+2)-
    (C (σ c)+C (σ a)*X^(k+2)+C (σ b)*X^(2*(k+2)))).eval x=0
  simp only [eval_sub,eval_add,eval_mul,eval_C,eval_pow,eval_X,conic_eval a b c x xn,←eq]
  rw [show 2*(k+2)=(k+2)+(k+2) by omega,pow_add]
  field_simp [xn] <;> ring

theorem cyclotomic_laurent {z : ℂ} {n e : ℕ} [NeZero n] (hz : IsPrimitiveRoot z n)
    (e2 : 2≤e) (unit : Nat.Coprime e n)
    {a b c : CyclotomicPowerWitness.circleField z} (ha : a≠0) (hc : c≠0)
    (S : Finset (CyclotomicPowerWitness.circleField z)) (roots : ∀x∈S,x^n=1)
    (matches : ∀x∈S,∃y : CyclotomicPowerWitness.circleField z,y^n=1 ∧ a+b*x+c/x=y+y⁻¹) :
    S.card≤2*e := by
  obtain ⟨σ,law⟩ := CyclotomicPowerWitness.physical_power hz (e:=e) unit
  exact laurent e2 σ law ha hc S roots matches

#print axioms powered_trace
#print axioms affine
#print axioms laurent
#print axioms cyclotomic_laurent

end Erdos132.CyclotomicPowerBounds
