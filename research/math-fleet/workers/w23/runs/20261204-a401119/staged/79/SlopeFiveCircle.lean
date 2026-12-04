import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]

/-- The input represented by a nonidentity element of the norm-one circle.
Replacing the parameter by its inverse selects the partner at increment one. -/
def normOneLift (w : K) : K := (w^2+1)⁻¹

theorem lift_square_add (a b : K) : (a+b)^2=a^2+b^2 := by
  change (a+b)^(2^1)=a^(2^1)+b^(2^1)
  rw [add_pow_char_pow]

theorem normOneLift_denom_ne_zero {w : K} (hw : w≠1) : w^2+1≠0 := by
  have h : w+1≠0 := fun e => hw (CharTwo.add_eq_zero.mp e)
  have hs := pow_ne_zero 2 h
  rwa [lift_square_add,one_pow] at hs

theorem normOneLift_ne_zero {w : K} (hw : w≠1) : normOneLift w≠0 :=
  inv_ne_zero (normOneLift_denom_ne_zero hw)

theorem normOneLift_add_one {w : K} (hw : w≠1) :
    normOneLift w+1=w^2/(w^2+1) := by
  have hd:=normOneLift_denom_ne_zero hw
  calc
    normOneLift w+1=(1+(w^2+1))/(w^2+1) := by
      rw [add_div, div_self hd,one_div,normOneLift]
    _ = _ := by rw [add_comm (w^2) 1,← add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem normOneLift_ratio {w : K} (hw : w≠1) :
    w^2=(normOneLift w+1)/normOneLift w := by
  apply (eq_div_iff (normOneLift_ne_zero hw)).mpr
  rw [normOneLift_add_one hw,normOneLift,div_eq_mul_inv]

theorem normOneLift_inv {w : K} (hw0 : w≠0) (hw1 : w≠1) :
    normOneLift w⁻¹=normOneLift w+1 := by
  have hs := pow_ne_zero 2 hw0
  rw [normOneLift_add_one hw1,normOneLift,inv_pow]
  have h : (w^2)⁻¹+1=(w^2+1)/(w^2) := by
    rw [add_div,div_self hs,one_div,add_comm]
  rw [h,inv_div]

theorem normOneLift_frobenius (w : K) (m : ℕ) :
    (normOneLift w)^(2^m)=normOneLift (w^(2^m)) := by
  have h : (w^2)^(2^m)=(w^(2^m))^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  unfold normOneLift
  rw [inv_pow,add_pow_char_pow,one_pow,h]

omit [CharP K 2] in
theorem normOneCircle_ne_zero {w : K} {m : ℕ} (h : w^(2^m+1)=1) : w≠0 := by
  intro e
  rw [e,zero_pow (Nat.succ_ne_zero (2^m))] at h
  exact zero_ne_one h

omit [CharP K 2] in
theorem normOneCircle_frobenius {w : K} {m : ℕ} (h : w^(2^m+1)=1) :
    w^(2^m)=w⁻¹ := by
  have hn := normOneCircle_ne_zero h
  apply mul_right_cancel₀ hn
  rw [←pow_succ,h,inv_mul_cancel₀ hn]

/-- A circle element supplies both exact hypotheses used by the Dickson
derivative formula. No finite field, degree choice, or square root is assumed. -/
theorem normOneLift_trace_and_ratio {w : K} {m : ℕ}
    (h : w^(2^m+1)=1) (hw : w≠1) :
    (normOneLift w)^(2^m)=normOneLift w+1 ∧
    w^2=(normOneLift w+1)/normOneLift w := by
  refine ⟨?_,normOneLift_ratio hw⟩
  rw [normOneLift_frobenius,normOneCircle_frobenius h,normOneLift_inv (normOneCircle_ne_zero h) hw]

theorem normOneLift_injective : Function.Injective (normOneLift (K:=K)) := by
  intro w v h
  have hp := congrArg (fun a : K => a⁻¹) h
  have hs : w^2+1=v^2+1 := by simpa only [normOneLift,inv_inv] using hp
  have he : w^2=v^2 := add_right_cancel hs
  by_contra hne
  have ha : w+v≠0 := fun e => hne (CharTwo.add_eq_zero.mp e)
  have hz : (w+v)^2=0 := by rw [lift_square_add,he,CharTwo.add_self_eq_zero]
  exact (pow_ne_zero 2 ha) hz

/-- This is the exact criterion for the unordered input pairs to coincide.
It requires no finset encoding and can directly be used to separate witnesses. -/
theorem normOneLift_pair_iff {w v : K} (hw0 : w≠0) (hw1 : w≠1) :
    (normOneLift v=normOneLift w ∨ normOneLift v=normOneLift w+1) ↔
      (v=w ∨ v=w⁻¹) := by
  rw [← normOneLift_inv hw0 hw1]
  exact or_congr normOneLift_injective.eq_iff normOneLift_injective.eq_iff

theorem normOneLift_not_fixed {w : K} {m : ℕ} (h : w^(2^m+1)=1) (hw : w≠1) :
    (normOneLift w)^(2^m)≠normOneLift w := by
  intro fix
  have he := (normOneLift_trace_and_ratio h hw).1
  rw [fix] at he
  have hz : (0:K)=1 := add_left_cancel (show normOneLift w+0=normOneLift w+1 by rw [add_zero]; exact he)
  exact zero_ne_one hz

omit [CharP K 2] in
/-- The circle has odd order dividing 2^m+1: this explicit square root uses
only group arithmetic, independently of a finite-field square-root API. -/
theorem normOneCircle_has_square_root {z : K} {m : ℕ} (hm : 0 < m)
    (hz : z^(2^m+1)=1) : ∃ w : K, w^(2^m+1)=1 ∧ w^2=z := by
  cases m with
  | zero => omega
  | succ k =>
    refine ⟨z^(2^k+1),?_,?_⟩
    · rw [←pow_mul,Nat.mul_comm,pow_mul,hz,one_pow]
    · have he : (2^k+1)*2=(2^(k+1)+1)+1 := by rw [pow_succ]; omega
      rw [←pow_mul,he,pow_succ,hz,one_mul]

/-- Conversely, every trace-one input has a circle parameter in the very
same field. The square root is constructed by raising its ratio to 2^(m-1)+1. -/
theorem exists_normOneLift_of_trace_one {x : K} {m : ℕ} (hm : 0 < m)
    (htr : x^(2^m)=x+1) : ∃ w : K, w^(2^m+1)=1 ∧ w≠1 ∧ normOneLift w=x := by
  have hx : x≠0 := by
    intro h
    rw [h,zero_pow (pow_ne_zero m (by decide : (2:ℕ)≠0)),zero_add] at htr
    exact zero_ne_one htr
  have hy : x+1≠0 := by
    intro h
    have hx1 : x=1 := CharTwo.add_eq_zero.mp h
    rw [h,hx1,one_pow] at htr
    exact one_ne_zero htr
  have hc : (x+1)^(2^m)=x := by rw [add_pow_char_pow,one_pow,htr,CharTwo.add_cancel_right]
  let z := (x+1)/x
  have hz0 : z≠0 := div_ne_zero hy hx
  have hz1 : z≠1 := by
    intro h
    have bad : x+1=x := by simpa using (div_eq_iff hx).mp h
    exact one_ne_zero (add_left_cancel (show x+1=x+0 by rw [add_zero]; exact bad))
  have hzq : z^(2^m)=z⁻¹ := by dsimp [z]; rw [div_pow,hc,htr,inv_div]
  have hz : z^(2^m+1)=1 := by rw [pow_succ,hzq,inv_mul_cancel₀ hz0]
  obtain ⟨w,hw,hwz⟩ := normOneCircle_has_square_root hm hz
  have hw1 : w≠1 := by
    intro e
    exact hz1 (by simpa [e] using hwz.symm)
  have hp : w^2*x=x+1 := (eq_div_iff hx).mp hwz
  have hr : (w^2+1)*x=1 := by
    rw [add_mul,hp,one_mul,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  refine ⟨w,hw,hw1,?_⟩
  apply mul_left_cancel₀ (normOneLift_denom_ne_zero hw1)
  rw [normOneLift,mul_inv_cancel₀ (normOneLift_denom_ne_zero hw1),hr]

end

section

variable {K : Type*} [Field K] [CharP K 2]

/-- The parameter on inverse pairs of nontrivial circle elements. -/
def normOneCoord (w : K) : K := w+w⁻¹

omit [CharP K 2] in
theorem normOneCoord_inv (w : K) : normOneCoord w⁻¹=normOneCoord w := by
  simp only [normOneCoord,inv_inv,add_comm]

/-- The circle coordinate loses precisely the distinction between w and w inverse. -/
theorem normOneCoord_eq_iff {v w : K} (hv : v≠0) (hw : w≠0) :
    normOneCoord v=normOneCoord w ↔ v=w ∨ v=w⁻¹ := by
  constructor
  · intro e
    have e' : v*(w+w⁻¹)=v^2+1 := by
      change v+v⁻¹=w+w⁻¹ at e
      rw [←e,mul_add,←pow_two,mul_inv_cancel₀ hv]
    have hz : (v+w)*(v+w⁻¹)=0 := by
      calc
        (v+w)*(v+w⁻¹) = (v^2+v*(w+w⁻¹))+w*w⁻¹ := by ring
        _ = (v^2+v^2)+(1+1) := by rw [e',mul_inv_cancel₀ hw]; ring
        _ = 0 := by rw [CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,zero_add]
    rcases mul_eq_zero.mp hz with ha|ha
    · exact Or.inl (CharTwo.add_eq_zero.mp ha)
    · exact Or.inr (CharTwo.add_eq_zero.mp ha)
  · rintro (rfl|rfl)
    · rfl
    · exact normOneCoord_inv _

theorem normOneCoord_ne_zero {w : K} (hw0 : w≠0) (hw1 : w≠1) :
    normOneCoord w≠0 := by
  intro h
  have hi : w=w⁻¹ := CharTwo.add_eq_zero.mp h
  have hs : w^2=1 := calc
    w^2=w*w := pow_two _
    _=w*w⁻¹ := congrArg (w*·) hi
    _=1 := mul_inv_cancel₀ hw0
  exact normOneLift_denom_ne_zero hw1 (by rw [hs,CharTwo.add_self_eq_zero])

theorem normOneCoord_fixed {w : K} {m : ℕ} (hw : w^(2^m+1)=1) :
    (normOneCoord w)^(2^m)=normOneCoord w := by
  unfold normOneCoord
  rw [add_pow_char_pow,inv_pow,normOneCircle_frobenius hw,inv_inv,add_comm]

/-- From the two circle roots, dividing one root by its coordinate gives
a trace-one Artin–Schreier root. This is the forward half of the H criterion. -/
theorem normOneCoord_quadratic_root {w : K} {m : ℕ} (hw : w^(2^m+1)=1) (hw1 : w≠1) :
    let h:=normOneCoord w
    let y:=w/h
    y^(2^m)=y+1 ∧ y^2+y=(h⁻¹)^2 := by
  let h:=normOneCoord w
  change (w/h)^(2^m)=w/h+1 ∧ (w/h)^2+w/h=(h⁻¹)^2
  have hw0:=normOneCircle_ne_zero hw
  have hh : h≠0 := normOneCoord_ne_zero hw0 hw1
  have hfix : h^(2^m)=h := normOneCoord_fixed hw
  have hadd : w+h=w⁻¹ := by
    change w+(w+w⁻¹)=w⁻¹
    rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  constructor
  · calc
      (w/h)^(2^m) = w⁻¹/h := by rw [div_pow,normOneCircle_frobenius hw,hfix]
      _ = (w+h)/h := by rw [hadd]
      _ = w/h+1 := by rw [add_div,div_self hh]
  · have hp : w^2+w*h=1 := calc
      w^2+w*h = (w^2+w^2)+w*w⁻¹ := by unfold h normOneCoord; ring
      _ = 1 := by rw [CharTwo.add_self_eq_zero,zero_add,mul_inv_cancel₀ hw0]
    apply mul_right_cancel₀ (pow_ne_zero 2 hh)
    calc
      ((w/h)^2+w/h)*h^2 = w^2+w*h := by field_simp
      _ = (h⁻¹)^2*h^2 := by rw [hp,←mul_pow,inv_mul_cancel₀ hh,one_pow]

/-- Conversely, every nonzero fixed h and trace-one root of its normalized
quadratic supply an actual nontrivial circle root in the current field. -/
theorem normOneCoord_of_quadratic_root {h y : K} {m : ℕ} (hh : h≠0)
    (hfix : h^(2^m)=h) (hyq : y^(2^m)=y+1) (hy : y^2+y=(h⁻¹)^2) :
    ∃ w : K, w^(2^m+1)=1 ∧ w≠1 ∧ normOneCoord w=h := by
  let w:=h*y
  have hp : w*(w+h)=1 := calc
    w*(w+h) = h^2*(y^2+y) := by unfold w; ring
    _ = 1 := by rw [hy,←mul_pow,mul_inv_cancel₀ hh,one_pow]
  have hw0 : w≠0 := by
    intro e
    rw [e,zero_mul] at hp
    exact zero_ne_one hp
  have hi : w+h=w⁻¹ := by
    apply mul_left_cancel₀ hw0
    rw [hp,mul_inv_cancel₀ hw0]
  have hwq : w^(2^m)=w+h := by
    unfold w
    rw [mul_pow,hfix,hyq,mul_add,mul_one]
  have hc : w^(2^m+1)=1 := by rw [pow_succ,hwq,mul_comm,hp]
  have eqh : normOneCoord w=h := by
    unfold normOneCoord
    rw [←hi,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  refine ⟨w,hc,?_,eqh⟩
  intro e
  exact hh (by rw [←eqh,e,normOneCoord,inv_one,CharTwo.add_self_eq_zero])

end

section

variable {K : Type*} [Field K]

/-- The two elementary symmetric identities needed for a translate of a
multiplicative cube coset. The condition on ω is explicit. -/
theorem slope_five_cubic_product (w x : K) (hw : w^2+w+1=0) (hc : w^3=1) :
    (1+x)*(1+w*x)*(1+w^2*x)=1+x^3 := by
  have h0 : 1+w+w^2=0 := by linear_combination hw
  have h1 : w+w^2+w^3=0 := by rw [hc];linear_combination hw
  calc
    (1+x)*(1+w*x)*(1+w^2*x)=1+(1+w+w^2)*x+(w+w^2+w^3)*x^2+w^3*x^3 := by ring
    _ = _ := by rw [h0,h1,hc];ring

variable [CharP K 2]

theorem slope_five_pair_products (w x : K) (hw : w^2+w+1=0) (hc : w^3=1) :
    (1+x)*(1+w*x)+(1+w*x)*(1+w^2*x)+(1+w^2*x)*(1+x)=1 := by
  have h0 : 1+w+w^2=0 := by linear_combination hw
  have h1 : w+w^2+w^3=0 := by rw [hc];linear_combination hw
  calc
    _ = (1+1+1)+(1+w+w^2)*(x+x)+(w+w^2+w^3)*x^2 := by ring
    _ = _ := by rw [h0,h1,CharTwo.add_self_eq_zero (1:K),zero_add];ring

theorem slope_five_reciprocal_sum (w x : K) (hw : w^2+w+1=0) (hc : w^3=1)
    (h : 1+x^3≠0) :
    (1+x)⁻¹+(1+w*x)⁻¹+(1+w^2*x)⁻¹=(1+x^3)⁻¹ := by
  let a:=1+x
  let b:=1+w*x
  let c:=1+w^2*x
  have prod : a*b*c=1+x^3 := slope_five_cubic_product w x hw hc
  have unit : a*b*c≠0 := fun e=>h (prod.symm.trans e)
  have ua : a≠0 := by intro e;exact unit (by rw [e,zero_mul,zero_mul])
  have ub : b≠0 := by intro e;exact unit (by rw [e,mul_zero,zero_mul])
  have uc : c≠0 := by intro e;exact unit (by rw [e,mul_zero])
  change a⁻¹+b⁻¹+c⁻¹=(1+x^3)⁻¹
  apply mul_right_cancel₀ unit
  calc
    (a⁻¹+b⁻¹+c⁻¹)*(a*b*c)=a⁻¹*a*(b*c)+b⁻¹*b*(c*a)+c⁻¹*c*(a*b) := by ring
    _ = 1 := by
      rw [inv_mul_cancel₀ ua,inv_mul_cancel₀ ub,inv_mul_cancel₀ uc,one_mul,one_mul,one_mul]
      calc
        b*c+c*a+a*b=a*b+b*c+c*a := by ring
        _ = 1 := slope_five_pair_products w x hw hc
    _ = (1+x^3)⁻¹*(a*b*c) := by rw [prod,inv_mul_cancel₀ h]

/-- The circle output at slope 5 becomes the square of a translated cube. -/
theorem slope_five_dickson_product {w : K} (hw : w≠0) :
    (w+w⁻¹)*(w^5+(w^5)⁻¹)=(((w+w⁻¹)+1)^3+1)^2 := by
  let h:=w+w⁻¹
  have square (a b : K) : (a+b)^2=a^2+b^2 := by
    change (a+b)^(2^1)=a^(2^1)+b^(2^1)
    rw [add_pow_char_pow]
  have d3 : w^3+(w⁻¹)^3 = h^3+h := by
    have h0 : h^3=(w^3+(w⁻¹)^3)+h := calc
      h^3=h^2*h := pow_succ _ _
      _=(w^2+(w⁻¹)^2)*(w+w⁻¹) := by dsimp [h];rw [square]
      _=(w^3+(w⁻¹)^3)+(w*w⁻¹)*h := by dsimp [h];ring
      _=_ := by rw [mul_inv_cancel₀ hw,one_mul]
    rw [h0,add_assoc,CharTwo.add_self_eq_zero h,add_zero]
  have d4 : w^4+(w⁻¹)^4=h^4 := calc
    _=(w^2+(w⁻¹)^2)^2 := by rw [square];ring
    _=h^4 := by rw [←square];dsimp [h];ring
  have d5 : w^5+(w⁻¹)^5=h^5+h^3+h := calc
    _=(w^5+(w⁻¹)^5)+((w^3+(w⁻¹)^3)+(w^3+(w⁻¹)^3)) := by
      rw [CharTwo.add_self_eq_zero,add_zero]
    _=(w^5+(w⁻¹)^5)+(w*w⁻¹)*(w^3+(w⁻¹)^3)+(w^3+(w⁻¹)^3) := by
      rw [mul_inv_cancel₀ hw,one_mul]
      exact (add_assoc _ _ _).symm
    _=h*(w^4+(w⁻¹)^4)+(w^3+(w⁻¹)^3) := by dsimp [h];ring
    _=_ := by rw [d4,d3];ring
  have shift : (h+1)^3+1=h^3+h^2+h := by
    calc
      _ = (h+1)^2*(h+1)+1 := by rw [pow_succ _ 2]
      _ = (h^3+h^2+h)+(1+1) := by rw [square,one_pow];ring
      _ = _ := by rw [CharTwo.add_self_eq_zero (1:K),add_zero]
  change h*(w^5+(w^5)⁻¹)=((h+1)^3+1)^2
  rw [←inv_pow,d5,shift,square,square]
  ring

end

end MathFleet.W23.A401119
