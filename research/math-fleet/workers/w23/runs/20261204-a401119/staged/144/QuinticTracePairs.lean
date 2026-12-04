import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.QuinticTraceField
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]

def oppositeTraceMap (F : K →+* K) (T : K) : K := (T+1)*F T

end

section

variable {K : Type*} [Field K] [CharP K 2]

def oppositeLinear (F : K →+* K) (T u : K) : K :=
  (T+1)*F u+u^2+T*u

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

def oppositeCoordinateMap (F : K →+* K) (c : K) (p : K×K) : K×K :=
  (oppositeTraceMap F p.1,p.1^2*c+p.1+1+oppositeLinear F p.1 p.2)

end

section

open scoped BigOperators

theorem opposite_origin_has_no_lower_root {K E : Type*} [Field K] [Field E] [CharP E 2]
    (i : K →+* E) (Q : E →+* E) (z : E) (hf : ∀ a : K,Q (i a)=i a)
    (hz : Q z=z+1) {c : K} (hc : i c=z^2+z) : ¬∃u : K,u^2+u=c := by
  rintro ⟨u,hu⟩
  have he : (i u)^2+i u=z^2+z := by simpa only [map_add,map_pow,hc] using congrArg i hu
  have hprod : (i u+z)*(i u+z+1)=0 := by
    linear_combination he+CharTwo.add_self_eq_zero (z^2+z+i u*z)
  have hfix : Q (i u+z)=i u+z := by
    rcases mul_eq_zero.mp hprod with h|h
    · rw [h,map_zero]
    · rw [CharTwo.add_eq_zero.mp h,map_one]
  rw [map_add,hf,hz] at hfix
  have bad : z+1=z := add_left_cancel hfix
  exact one_ne_zero (add_left_cancel (show z+1=z+0 by simpa only [add_zero] using bad))

end

section

open scoped BigOperators

theorem opposite_trace_basis_injective {K E : Type*} [Field K] [Field E] [CharP E 2]
    (i : K →+* E) (Q : E →+* E) (z : E) (hf : ∀ a : K,Q (i a)=i a) (hz : Q z=z+1) :
    Function.Injective (fun p : K×K => i p.1*z+i p.2) := by
  let f := fun p : K×K => i p.1*z+i p.2
  have tr (p : K×K) : f p+Q (f p)=i p.1 := by
    simp only [f,map_add,map_mul,hf,hz]
    linear_combination CharTwo.add_self_eq_zero (i p.1*z+i p.2)
  intro p t e
  have h : p.1=t.1 := i.injective ((tr p).symm.trans ((congrArg (fun x => x+Q x) e).trans (tr t)))
  apply Prod.ext h
  apply i.injective
  change i p.1*z+i p.2=i t.1*z+i t.2 at e
  rw [h] at e
  exact add_left_cancel e

end

section

variable {K : Type*} [Field K] [CharP K 2]

def oppositeDerivative (F Q : K →+* K) (x : K) : K :=
  (x+1)*F (x+1)*Q (x+1)+x*F x*Q x

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_actual_derivative (k m : ℕ) (x : K) :
    oppositeDerivative (iterateFrobenius K 2 k) (iterateFrobenius K 2 m) x=
      (x+1)^(2^m+2^k+1)+x^(2^m+2^k+1) := by
  simp only [oppositeDerivative,iterateFrobenius_def,pow_add,pow_one]
  ring

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_derivative_normal (F Q : K →+* K) (x : K) :
    oppositeDerivative F Q x=(x+Q x+1)*F x+x*Q x+(x+Q x+1) := by
  simp only [oppositeDerivative,map_add,map_one]
  linear_combination (x*F x*Q x)*CharTwo.add_self_eq_zero (1:K)

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_derivative_slice (F Q : K →+* K) (x u : K) (hu : Q u=u) :
    oppositeDerivative F Q (x+u)=oppositeDerivative F Q x+oppositeLinear F (x+Q x) u := by
  have he : x+u+Q (x+u)=x+Q x := by
    rw [map_add,hu]
    linear_combination CharTwo.add_self_eq_zero u
  rw [opposite_derivative_normal,opposite_derivative_normal,he,map_add,map_add,hu]
  unfold oppositeLinear
  ring

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_origin_value (F Q : K →+* K) (T z : K) (hT : Q T=T) (hz : z+Q z=1) :
    oppositeDerivative F Q (T*z)=oppositeTraceMap F T*F z+T^2*(z^2+z)+(T+1) := by
  have hq : Q z=z+1 := by linear_combination hz+CharTwo.add_self_eq_zero (Q z)-CharTwo.add_self_eq_zero (z+Q z)
  have ht : T*z+Q (T*z)=T := by rw [map_mul,hT];linear_combination T*hz
  rw [opposite_derivative_normal,ht,map_mul,map_mul,hT,hq]
  unfold oppositeTraceMap
  ring

end

section

open OMA.S_oeis_a401119

theorem opposite_full_coordinate_presentation {m : ℕ} (hm : 0 < m) (k : ℕ)
    [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)]
    [Fintype (GaloisField 2 (m+m))] [DecidableEq (GaloisField 2 (m+m))] :
    ∃ c : GaloisField 2 m,kloTraceSign m c= -1 ∧
      ∃ (e : (GaloisField 2 m × GaloisField 2 m) ≃ GaloisField 2 (m+m))
        (Y : GaloisField 2 m × GaloisField 2 m → GaloisField 2 (m+m)),Function.Injective Y ∧
        ∀ p,Y (oppositeCoordinateMap (iterateFrobenius (GaloisField 2 m) 2 k) c p)=
          (e p+1)^(2^m+2^k+1)+(e p)^(2^m+2^k+1) := by
  classical
  let K := GaloisField 2 m
  let E := GaloisField 2 (m+m)
  let F := iterateFrobenius E 2 k
  let F0 := iterateFrobenius K 2 k
  let Q := iterateFrobenius E 2 m
  obtain ⟨i0⟩ := galoisField_subfield_embeds (t:=m) (n:=m+m) hm.ne' (by omega) (dvd_add (dvd_refl m) (dvd_refl m))
  let i : K →+* E := i0.toRingHom
  obtain ⟨z,hz⟩ := norm_eight_exists_trace_one hm
  have fixes (a : K) : Q (i a)=i a := by
    change (i a)^(2^m)=i a
    rw [←map_pow,←GaloisField.card 2 m hm.ne',Nat.card_eq_fintype_card,FiniteField.pow_card]
  have fmap (a : K) : F (i a)=i (F0 a) := (map_pow i a (2^k)).symm
  have commute (x : E) : Q (F x)=F (Q x) := by
    change (x^(2^k))^(2^m)=(x^(2^m))^(2^k)
    rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have hzq : Q z=z+1 := hz
  have hsq : Q (z^2+z)=z^2+z := by
    rw [map_add,map_pow,hzq]
    linear_combination CharTwo.add_self_eq_zero (z+1)
  have hin : z^2+z∈Set.range i := by
    rw [finite_subfield_is_frobenius_fixed hm i]
    exact hsq
  obtain ⟨c,hc⟩ := hin
  have hn := opposite_origin_has_no_lower_root i Q z fixes hzq hc
  have hcneg : kloTraceSign m c= -1 := (klo_trace_sign_cases m c).resolve_left fun h =>
    hn ((galoisField_artinSchreier_iff_algebraTrace hm.ne' c).mpr ((klo_trace_sign_one_iff m c).mp h))
  let X := fun p : K×K => i p.1*z+i p.2
  let Y := fun p : K×K => i p.1*F z+i p.2
  have yi : Function.Injective Y := opposite_trace_basis_injective i Q (F z) fixes (by
    rw [commute,hzq,map_add,map_one])
  have xi : Function.Injective X := opposite_trace_basis_injective i Q z fixes hzq
  have hcard : Fintype.card (K×K)=Fintype.card E := by
    rw [Fintype.card_prod,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card]
    rw [GaloisField.card 2 m hm.ne',GaloisField.card 2 (m+m) (by omega),pow_add]
  let e : K×K ≃ E := Equiv.ofBijective X ((Fintype.bijective_iff_injective_and_card X).mpr ⟨xi,hcard⟩)
  refine ⟨c,hcneg,e,Y,yi,?_⟩
  rintro ⟨T,u⟩
  change i (oppositeTraceMap F0 T)*F z+i (T^2*c+T+1+oppositeLinear F0 T u)=
    (X (T,u)+1)^(2^m+2^k+1)+X (T,u)^(2^m+2^k+1)
  rw [←opposite_actual_derivative k m]
  change _=oppositeDerivative F Q (i T*z+i u)
  have zadd : z+Q z=1 := by rw [hzq,CharTwo.add_cancel_left]
  rw [opposite_derivative_slice F Q _ _ (fixes u),
    opposite_origin_value F Q (i T) z (fixes T) zadd]
  have htr : i T*z+Q (i T*z)=i T := by rw [map_mul,fixes,←mul_add,zadd,mul_one]
  rw [htr]
  simp only [oppositeTraceMap,oppositeLinear,map_add,map_mul,map_pow,map_one,hc,fmap]
  ring

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_trace_pair_iff (F : K →+* K) (T d : K) :
    oppositeTraceMap F (T+d)=oppositeTraceMap F T ↔ d*F T=(T+d+1)*F d := by
  simp only [oppositeTraceMap,map_add]
  constructor <;> intro e
  · linear_combination e-CharTwo.add_self_eq_zero ((T+d+1)*F d)
  · linear_combination e+CharTwo.add_self_eq_zero ((T+d+1)*F d)

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

noncomputable def oppositeCrossPairs [Fintype K] [DecidableEq K] (F : K →+* K) (T S b : K) : Finset (K×K) :=
  Finset.univ.filter (fun p => oppositeLinear F T p.1+oppositeLinear F S p.2=b)

end

section

variable {K : Type*} [Field K] [CharP K 2]

def oppositeAdjoint (F J : K →+* K) (T y : K) : K :=
  y*(T+1)+J y+F (y*T)

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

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

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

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

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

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
    have hfct : (∑ a : K,∑ z : K,χ (y*(V (a,z)+b)))=
        (∑ a : K,χ (y*oppositeLinear F T a))*(∑ z : K,χ (y*oppositeLinear F S z))*χ (y*b) := by
      rw [Finset.sum_mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun z _ => hterm a z)
    rw [hfct,opposite_single_character_sum ha ho F J hF hcF hcJ T y,
      opposite_single_character_sum ha ho F J hF hcF hcJ S y]
    by_cases ht : oppositeAdjoint F J T y=0 <;> by_cases hs : oppositeAdjoint F J S y=0 <;>
      simp [ht,hs,q] <;> ring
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

end

section

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem opposite_adjoint_shift (F J : K →+* K) (T d y : K) :
    oppositeAdjoint F J (T+d) y=oppositeAdjoint F J T y+(y*d+F (y*d)) := by
  simp only [oppositeAdjoint,map_mul,map_add]
  ring

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_adjoint_scaled (F J : K →+* K) (T d y : K)
    (he : oppositeTraceMap F (T+d)=oppositeTraceMap F T) (hf : F (y*d)=y*d) :
    d*oppositeAdjoint F J T y=d*(J y+y*d) := by
  have hp := (opposite_trace_pair_iff F T d).mp he
  rw [map_mul] at hf
  calc
    _=d*y*(T+1)+d*J y+F y*(d*F T) := by rw [oppositeAdjoint,map_mul];ring
    _=d*y*(T+1)+d*J y+(F y*F d)*(T+d+1) := by rw [hp]; ring
    _=_ := by rw [hf];linear_combination (y*d)*CharTwo.add_self_eq_zero (T+1)

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_common_iff (F J : K →+* K) (T d y : K) (hd : d≠0)
    (he : oppositeTraceMap F (T+d)=oppositeTraceMap F T) :
    oppositeAdjoint F J T y=0 ∧ oppositeAdjoint F J (T+d) y=0 ↔ F (y*d)=y*d ∧ J y=y*d := by
  rw [opposite_adjoint_shift]
  constructor
  · rintro ⟨h0,h1⟩
    rw [h0,zero_add] at h1
    have hf := (CharTwo.add_eq_zero.mp h1).symm
    have hh := opposite_adjoint_scaled F J T d y he hf
    rw [h0,mul_zero] at hh
    exact ⟨hf,CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hd)⟩
  · rintro ⟨hf,hj⟩
    have hh := opposite_adjoint_scaled F J T d y he hf
    rw [hj,CharTwo.add_self_eq_zero,mul_zero] at hh
    have h0 := (mul_eq_zero.mp hh).resolve_left hd
    exact ⟨h0,by rw [h0,hf,CharTwo.add_self_eq_zero,add_zero]⟩

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_common_nonzero_iff (F J : K →+* K) (hF : ∀ v : K,F v=(J v)^2)
    (T d y : K) (hd : d≠0) (hy : y≠0) (he : oppositeTraceMap F (T+d)=oppositeTraceMap F T) :
    oppositeAdjoint F J T y=0 ∧ oppositeAdjoint F J (T+d) y=0 ↔ F d=d ∧ y=(d⁻¹)^2 := by
  rw [opposite_common_iff F J T d y hd he]
  constructor
  · rintro ⟨hf,hj⟩
    have hz : y*d≠0 := mul_ne_zero hy hd
    have hh := hf
    rw [map_mul,hF y,hj] at hh
    have hmul : (y*d)*F d=1 := by
      apply mul_left_cancel₀ hz
      linear_combination hh
    have hfix : y*d*F (F d)=1 := by
      simpa only [map_mul,map_one,hf] using congrArg F hmul
    have hdd : F d=d := F.injective (mul_left_cancel₀ hz (hfix.trans hmul.symm))
    refine ⟨hdd,?_⟩
    rw [hdd] at hmul
    field_simp [hd]
    linear_combination hmul
  · rintro ⟨hdd,rfl⟩
    have hjs : J d ^ 2=d := (hF d).symm.trans hdd
    constructor
    · simp only [map_mul,map_pow,map_inv₀,hdd]
    · rw [map_pow,map_inv₀,inv_pow,hjs]
      field_simp [hd]

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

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

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_offset_character {χ : K → ℤ} (ha : ∀ x y,χ (x+y)=χ x*χ y)
    {c d : K} (hc : χ c= -1) (hd : d≠0) :
    χ ((d⁻¹)^2*(d^2*c+d))= -χ (d⁻¹) := by
  have he : (d⁻¹)^2*(d^2*c+d)=c+d⁻¹ := by field_simp;ring
  rw [he,ha,hc,neg_one_mul]

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_cross_offset_exact [Fintype K] [DecidableEq K] {χ : K → ℤ}
    (h0 : χ 0=1) (ha : ∀ x y,χ (x+y)=χ x*χ y)
    (ho : ∀ t : K,(∑ a : K,χ (a*t))=if t=0 then (Fintype.card K:ℤ) else 0)
    (F J : K →+* K) (hF : ∀ v : K,F v=(J v)^2)
    (hcF : ∀ v : K,χ (F v)=χ v) (hcJ : ∀ v : K,χ (J v)=χ v)
    (T d c : K) (hc : χ c= -1) (hd : d≠0) (he : oppositeTraceMap F (T+d)=oppositeTraceMap F T) :
    ((oppositeCrossPairs F T (T+d) (d^2*c+d)).card:ℤ)=
      Fintype.card K*(1-if F d=d then χ (d⁻¹) else 0) := by
  rw [opposite_trace_pair_exact h0 ha ho F J hF hcF hcJ _ _ _ hd he,
    opposite_offset_character ha hc hd]
  by_cases hf : F d=d <;> simp [hf,sub_eq_add_neg]

end

section

theorem opposite_trace_sign_frob {m : ℕ} (hm : 0 < m) (k : ℕ) (x : GaloisField 2 m) :
    kloTraceSign m (iterateFrobenius (GaloisField 2 m) 2 k x)=kloTraceSign m x := by
  change kloTraceSign m (x^(2^k))=_
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul]
    rw [klo_AS_sign_square_input (kloTraceSign m) (klo_trace_sign_add m) (klo_trace_sign_cases m)
      (fun z => (galoisField_artinSchreier_iff_algebraTrace hm.ne' z).trans (klo_trace_sign_one_iff m z).symm)]
    exact ih

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_linear_add (F : K →+* K) (T u v : K) :
    oppositeLinear F T (u+v)=oppositeLinear F T u+oppositeLinear F T v := by
  have h2 : (u+v)^2=u^2+v^2 := by
    change (u+v)^(2^1)=u^(2^1)+v^(2^1)
    rw [add_pow_char_pow]
  simp only [oppositeLinear,map_add,h2]
  ring

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_coordinate_equal (F : K →+* K) (c T S u v : K) :
    oppositeCoordinateMap F c (T,u)=oppositeCoordinateMap F c (S,v) ↔
      oppositeTraceMap F T=oppositeTraceMap F S ∧
      oppositeLinear F T u+oppositeLinear F S v=(T+S)^2*c+(T+S) := by
  change (_,_) = (_,_) ↔ _
  rw [Prod.mk.injEq]
  apply and_congr_right
  intro _
  constructor <;> intro e
  · linear_combination e + CharTwo.add_self_eq_zero (oppositeLinear F S v-T^2*c-T-S*T*c)
  · linear_combination e - CharTwo.add_self_eq_zero (oppositeLinear F S v-T^2*c-T-S*T*c)

end

end MathFleet.W23.A401119
