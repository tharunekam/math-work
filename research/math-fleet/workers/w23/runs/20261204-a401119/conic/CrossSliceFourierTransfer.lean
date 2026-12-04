import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

open scoped BigOperators

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_actual_derivative (k m : ℕ) (x : K) :
    oppositeDerivative (iterateFrobenius K 2 k) (iterateFrobenius K 2 m) x=
      (x+1)^(2^m+2^k+1)+x^(2^m+2^k+1) := by
  simp only [oppositeDerivative,iterateFrobenius_def,pow_add,pow_one]
  ring

omit [CharP K 2] in
theorem opposite_adjoint_character {χ : K → ℤ} (ha : ∀ x y, χ (x+y)=χ x*χ y)
    (F J : K →+* K) (hF : ∀ v : K,F v=(J v)^2)
    (hcF : ∀ v : K,χ (F v)=χ v) (hcJ : ∀ v : K,χ (J v)=χ v) (T y u : K) :
    χ (y*oppositeLinear F T u)=χ (F u*oppositeAdjoint F J T y) := by
  have h2 : χ (y*u^2)=χ (J y*F u) := by
    rw [←hcJ (y*u^2),map_mul,map_pow,←hF]
  have h3 : χ ((y*T)*u)=χ (F (y*T)*F u) := by rw [←hcF ((y*T)*u),map_mul]
  have e : y*oppositeLinear F T u=y*(T+1)*F u+y*u^2+(y*T)*u := by
    unfold oppositeLinear
    ring
  have e' : F u*oppositeAdjoint F J T y=y*(T+1)*F u+J y*F u+F (y*T)*F u := by
    unfold oppositeAdjoint
    ring
  rw [e,e',ha,ha,ha,ha,h2,h3]

omit [CharP K 2] in
theorem opposite_single_character_sum [Fintype K] [DecidableEq K] {χ : K → ℤ}
    (ha : ∀ x y, χ (x+y)=χ x*χ y)
    (ho : ∀ t : K, (∑ a : K,χ (a*t))=if t=0 then (Fintype.card K:ℤ) else 0)
    (F J : K →+* K) (hF : ∀ v : K,F v=(J v)^2)
    (hcF : ∀ v : K,χ (F v)=χ v) (hcJ : ∀ v : K,χ (J v)=χ v) (T y : K) :
    (∑ u : K, χ (y*oppositeLinear F T u))=
      if oppositeAdjoint F J T y=0 then (Fintype.card K : ℤ) else 0 := by
  let E : K ≃ K := Equiv.ofBijective F (Finite.injective_iff_bijective.mp F.injective)
  calc
    _=∑ u : K,χ (F u*oppositeAdjoint F J T y) := by
      apply Finset.sum_congr rfl
      intro u _
      exact opposite_adjoint_character ha F J hF hcF hcJ T y u
    _=∑ u : K,χ (u*oppositeAdjoint F J T y) := E.sum_comp (fun u => χ (u*oppositeAdjoint F J T y))
    _=_ := ho _

noncomputable def oppositeCrossPairs [Fintype K] [DecidableEq K] (F : K →+* K) (T S b : K) : Finset (K×K) :=
  Finset.univ.filter (fun p => oppositeLinear F T p.1+oppositeLinear F S p.2=b)

theorem opposite_cross_fourier [Fintype K] [DecidableEq K] {χ : K → ℤ}
    (ha : ∀ x y, χ (x+y)=χ x*χ y)
    (ho : ∀ t : K, (∑ a : K, χ (a*t))=if t=0 then (Fintype.card K:ℤ) else 0)
    (F J : K →+* K) (hF : ∀ v : K,F v=(J v)^2)
    (hcF : ∀ v : K,χ (F v)=χ v) (hcJ : ∀ v : K,χ (J v)=χ v) (T S b : K) :
    ((oppositeCrossPairs F T S b).card:ℤ)=(Fintype.card K:ℤ)*
      ∑ y : K, if oppositeAdjoint F J T y=0 ∧ oppositeAdjoint F J S y=0 then χ (y*b) else 0 := by
  classical
  let q : ℤ := Fintype.card K
  let V := fun p : K×K => oppositeLinear F T p.1+oppositeLinear F S p.2
  have hp (p : K×K) : (∑ y : K,χ (y*(V p+b)))=if V p=b then q else 0 := by
    rw [ho,CharTwo.add_eq_zero]
  have hrow (y : K) :
      (∑ p : K×K,χ (y*(V p+b)))=
      (if oppositeAdjoint F J T y=0 ∧ oppositeAdjoint F J S y=0 then χ (y*b) else 0)*(q*q) := by
    rw [Fintype.sum_prod_type]
    have hterm (a z : K) : χ (y*(V (a,z)+b))=
        χ (y*oppositeLinear F T a)*χ (y*oppositeLinear F S z)*χ (y*b) := by
      simp only [V,mul_add,ha]
    simp_rw [hterm,←Finset.sum_mul,←Finset.mul_sum]
    rw [opposite_single_character_sum ha ho F J hF hcF hcJ T y,
      opposite_single_character_sum ha ho F J hF hcF hcJ S y]
    by_cases ht : oppositeAdjoint F J T y=0 <;> by_cases hs : oppositeAdjoint F J S y=0 <;>
      simp only [ht,hs,if_true,if_false,zero_mul,mul_zero,true_and,true_ite,
        false_and,and_false,and_true,ite_false,q] <;> ring
  have he : ((oppositeCrossPairs F T S b).card:ℤ)*q=
      (∑ y : K, if oppositeAdjoint F J T y=0 ∧ oppositeAdjoint F J S y=0 then χ (y*b) else 0)*(q*q) := calc
    _=∑ p : K×K, if V p=b then q else 0 := by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      rfl
    _=∑ p : K×K, ∑ y : K,χ (y*(V p+b)) := by simp_rw [hp]
    _=∑ y : K, ∑ p : K×K,χ (y*(V p+b)) := Finset.sum_comm
    _=_ := by simp_rw [hrow];rw [Finset.sum_mul]
  have hq : q≠0 := by dsimp [q];positivity
  apply mul_right_cancel₀ hq
  change _*q=(_* _)*q
  linear_combination he

theorem opposite_trace_pair_exact [Fintype K] [DecidableEq K] {χ : K → ℤ}
    (h0 : χ 0=1) (ha : ∀ x y, χ (x+y)=χ x*χ y)
    (ho : ∀ t : K, (∑ a : K,χ (a*t))=if t=0 then (Fintype.card K:ℤ) else 0)
    (F J : K →+* K) (hF : ∀ v : K,F v=(J v)^2)
    (hcF : ∀ v : K,χ (F v)=χ v) (hcJ : ∀ v : K,χ (J v)=χ v)
    (T d b : K) (hd : d≠0) (he : oppositeTraceMap F (T+d)=oppositeTraceMap F T) :
    ((oppositeCrossPairs F T (T+d) b).card:ℤ)=(Fintype.card K:ℤ)*
      (1+if F d=d then χ ((d⁻¹)^2*b) else 0) := by
  rw [opposite_cross_fourier ha ho F J hF hcF hcJ]
  apply congrArg ((Fintype.card K:ℤ)*·)
  have hden : (d⁻¹)^2≠0 := pow_ne_zero _ (inv_ne_zero hd)
  have hh (y : K) :
      (if oppositeAdjoint F J T y=0 ∧ oppositeAdjoint F J (T+d) y=0 then χ (y*b) else 0)=
      (if y=0 then 1 else 0)+(if y=(d⁻¹)^2 then (if F d=d then χ ((d⁻¹)^2*b) else 0) else 0) := by
    by_cases hy : y=0
    · subst y
      simp [oppositeAdjoint,h0,Ne.symm hden]
    rw [opposite_common_nonzero_iff F J hF T d y hd hy he,if_neg hy,zero_add]
    by_cases heq : y=(d⁻¹)^2
    · subst y
      simp
    · simp [heq]
  simp_rw [hh]
  rw [Finset.sum_add_distrib]
  simp

end MathFleet.W23.A401119
