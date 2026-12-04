import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

/-- Coefficients of a polynomial-basis word in GF(2)[X]/(1+X+...+X^12). -/
def phi13Decode (a : ℕ) (i : Fin 12) : ZMod 2 := (a / 2^i.val : ℕ)

def phi13Convolution (u v : Fin 12 → ZMod 2) : Fin 23 → ZMod 2 :=
  ![u 0*v 0, u 0*v 1+u 1*v 0, u 0*v 2+u 1*v 1+u 2*v 0, u 0*v 3+u 1*v 2+u 2*v 1+u 3*v 0, u 0*v 4+u 1*v 3+u 2*v 2+u 3*v 1+u 4*v 0, u 0*v 5+u 1*v 4+u 2*v 3+u 3*v 2+u 4*v 1+u 5*v 0, u 0*v 6+u 1*v 5+u 2*v 4+u 3*v 3+u 4*v 2+u 5*v 1+u 6*v 0, u 0*v 7+u 1*v 6+u 2*v 5+u 3*v 4+u 4*v 3+u 5*v 2+u 6*v 1+u 7*v 0, u 0*v 8+u 1*v 7+u 2*v 6+u 3*v 5+u 4*v 4+u 5*v 3+u 6*v 2+u 7*v 1+u 8*v 0, u 0*v 9+u 1*v 8+u 2*v 7+u 3*v 6+u 4*v 5+u 5*v 4+u 6*v 3+u 7*v 2+u 8*v 1+u 9*v 0, u 0*v 10+u 1*v 9+u 2*v 8+u 3*v 7+u 4*v 6+u 5*v 5+u 6*v 4+u 7*v 3+u 8*v 2+u 9*v 1+u 10*v 0, u 0*v 11+u 1*v 10+u 2*v 9+u 3*v 8+u 4*v 7+u 5*v 6+u 6*v 5+u 7*v 4+u 8*v 3+u 9*v 2+u 10*v 1+u 11*v 0, u 1*v 11+u 2*v 10+u 3*v 9+u 4*v 8+u 5*v 7+u 6*v 6+u 7*v 5+u 8*v 4+u 9*v 3+u 10*v 2+u 11*v 1, u 2*v 11+u 3*v 10+u 4*v 9+u 5*v 8+u 6*v 7+u 7*v 6+u 8*v 5+u 9*v 4+u 10*v 3+u 11*v 2, u 3*v 11+u 4*v 10+u 5*v 9+u 6*v 8+u 7*v 7+u 8*v 6+u 9*v 5+u 10*v 4+u 11*v 3, u 4*v 11+u 5*v 10+u 6*v 9+u 7*v 8+u 8*v 7+u 9*v 6+u 10*v 5+u 11*v 4, u 5*v 11+u 6*v 10+u 7*v 9+u 8*v 8+u 9*v 7+u 10*v 6+u 11*v 5, u 6*v 11+u 7*v 10+u 8*v 9+u 9*v 8+u 10*v 7+u 11*v 6, u 7*v 11+u 8*v 10+u 9*v 9+u 10*v 8+u 11*v 7, u 8*v 11+u 9*v 10+u 10*v 9+u 11*v 8, u 9*v 11+u 10*v 10+u 11*v 9, u 10*v 11+u 11*v 10, u 11*v 11]

/-- Linear reduction: coefficient 12 adds to all twelve low coefficients;
degrees 13..22 wrap around since zeta^13=1. -/
def phi13Mul (u v : Fin 12 → ZMod 2) : Fin 12 → ZMod 2 :=
  let c:=phi13Convolution u v
  ![c 0+c 12+c 13, c 1+c 12+c 14, c 2+c 12+c 15, c 3+c 12+c 16, c 4+c 12+c 17, c 5+c 12+c 18, c 6+c 12+c 19, c 7+c 12+c 20, c 8+c 12+c 21, c 9+c 12+c 22, c 10+c 12, c 11+c 12]

variable {K : Type*} [Field K]

def phi13Eval (ι : ZMod 2 →+* K) (ζ : K) (v : Fin 12 → ZMod 2) : K :=
  ι (v 0)+ι (v 1)*ζ+ι (v 2)*ζ^2+ι (v 3)*ζ^3+ι (v 4)*ζ^4+ι (v 5)*ζ^5+ι (v 6)*ζ^6+ι (v 7)*ζ^7+ι (v 8)*ζ^8+ι (v 9)*ζ^9+ι (v 10)*ζ^10+ι (v 11)*ζ^11

def phi13WordVal (ι : ZMod 2 →+* K) (ζ : K) (a : ℕ) : K := phi13Eval ι ζ (phi13Decode a)

theorem phi13_eval_add (ι : ZMod 2 →+* K) (ζ : K) (u v : Fin 12 → ZMod 2) :
    phi13Eval ι ζ (u+v)=phi13Eval ι ζ u+phi13Eval ι ζ v := by
  simp only [phi13Eval, Pi.add_apply, map_add]
  ring

theorem phi13_pow_thirteen [CharP K 2] (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) : ζ^13=1 := by
  have h2 : (1:K)+1=0 := CharTwo.add_self_eq_zero _
  calc
    ζ^13=ζ*ζ^12 := by ring
    _=ζ*(1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) := congrArg (ζ*·) hζ
    _=ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11+ζ^12 := by ring
    _=1 := by rw [hζ]; linear_combination (ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11)*h2

set_option maxHeartbeats 1500000 in
theorem phi13_eval_mul [CharP K 2] (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) (u v : Fin 12 → ZMod 2) :
    phi13Eval ι ζ (phi13Mul u v)=phi13Eval ι ζ u*phi13Eval ι ζ v := by
  let c:=phi13Convolution u v
  have h13:=phi13_pow_thirteen ζ hζ
  have h14 : ζ^14=ζ := by
    calc
      _=ζ^13*ζ^1 := by ring
      _=_ := by simp only [h13,one_mul,pow_one]
  have h15 : ζ^15=ζ^2 := by
    calc
      _=ζ^13*ζ^2 := by ring
      _=_ := by rw [h13,one_mul]
  have h16 : ζ^16=ζ^3 := by
    calc
      _=ζ^13*ζ^3 := by ring
      _=_ := by rw [h13,one_mul]
  have h17 : ζ^17=ζ^4 := by
    calc
      _=ζ^13*ζ^4 := by ring
      _=_ := by rw [h13,one_mul]
  have h18 : ζ^18=ζ^5 := by
    calc
      _=ζ^13*ζ^5 := by ring
      _=_ := by rw [h13,one_mul]
  have h19 : ζ^19=ζ^6 := by
    calc
      _=ζ^13*ζ^6 := by ring
      _=_ := by rw [h13,one_mul]
  have h20 : ζ^20=ζ^7 := by
    calc
      _=ζ^13*ζ^7 := by ring
      _=_ := by rw [h13,one_mul]
  have h21 : ζ^21=ζ^8 := by
    calc
      _=ζ^13*ζ^8 := by ring
      _=_ := by rw [h13,one_mul]
  have h22 : ζ^22=ζ^9 := by
    calc
      _=ζ^13*ζ^9 := by ring
      _=_ := by rw [h13,one_mul]
  calc
    phi13Eval ι ζ (phi13Mul u v)=ι (c 0)+ι (c 1)*ζ+ι (c 2)*ζ^2+ι (c 3)*ζ^3+ι (c 4)*ζ^4+ι (c 5)*ζ^5+ι (c 6)*ζ^6+ι (c 7)*ζ^7+ι (c 8)*ζ^8+ι (c 9)*ζ^9+ι (c 10)*ζ^10+ι (c 11)*ζ^11+ι (c 12)*ζ^12+ι (c 13)*ζ^13+ι (c 14)*ζ^14+ι (c 15)*ζ^15+ι (c 16)*ζ^16+ι (c 17)*ζ^17+ι (c 18)*ζ^18+ι (c 19)*ζ^19+ι (c 20)*ζ^20+ι (c 21)*ζ^21+ι (c 22)*ζ^22 := by
      change ι (c 0+c 12+c 13)+ι (c 1+c 12+c 14)*ζ+ι (c 2+c 12+c 15)*ζ^2+ι (c 3+c 12+c 16)*ζ^3+ι (c 4+c 12+c 17)*ζ^4+ι (c 5+c 12+c 18)*ζ^5+ι (c 6+c 12+c 19)*ζ^6+ι (c 7+c 12+c 20)*ζ^7+ι (c 8+c 12+c 21)*ζ^8+ι (c 9+c 12+c 22)*ζ^9+ι (c 10+c 12)*ζ^10+ι (c 11+c 12)*ζ^11=_
      rw [hζ,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22]
      simp only [map_add]
      ring
    _ = phi13Eval ι ζ u*phi13Eval ι ζ v := by
      change ι (u 0*v 0)+ι (u 0*v 1+u 1*v 0)*ζ+ι (u 0*v 2+u 1*v 1+u 2*v 0)*ζ^2+ι (u 0*v 3+u 1*v 2+u 2*v 1+u 3*v 0)*ζ^3+ι (u 0*v 4+u 1*v 3+u 2*v 2+u 3*v 1+u 4*v 0)*ζ^4+ι (u 0*v 5+u 1*v 4+u 2*v 3+u 3*v 2+u 4*v 1+u 5*v 0)*ζ^5+ι (u 0*v 6+u 1*v 5+u 2*v 4+u 3*v 3+u 4*v 2+u 5*v 1+u 6*v 0)*ζ^6+ι (u 0*v 7+u 1*v 6+u 2*v 5+u 3*v 4+u 4*v 3+u 5*v 2+u 6*v 1+u 7*v 0)*ζ^7+ι (u 0*v 8+u 1*v 7+u 2*v 6+u 3*v 5+u 4*v 4+u 5*v 3+u 6*v 2+u 7*v 1+u 8*v 0)*ζ^8+ι (u 0*v 9+u 1*v 8+u 2*v 7+u 3*v 6+u 4*v 5+u 5*v 4+u 6*v 3+u 7*v 2+u 8*v 1+u 9*v 0)*ζ^9+ι (u 0*v 10+u 1*v 9+u 2*v 8+u 3*v 7+u 4*v 6+u 5*v 5+u 6*v 4+u 7*v 3+u 8*v 2+u 9*v 1+u 10*v 0)*ζ^10+ι (u 0*v 11+u 1*v 10+u 2*v 9+u 3*v 8+u 4*v 7+u 5*v 6+u 6*v 5+u 7*v 4+u 8*v 3+u 9*v 2+u 10*v 1+u 11*v 0)*ζ^11+ι (u 1*v 11+u 2*v 10+u 3*v 9+u 4*v 8+u 5*v 7+u 6*v 6+u 7*v 5+u 8*v 4+u 9*v 3+u 10*v 2+u 11*v 1)*ζ^12+ι (u 2*v 11+u 3*v 10+u 4*v 9+u 5*v 8+u 6*v 7+u 7*v 6+u 8*v 5+u 9*v 4+u 10*v 3+u 11*v 2)*ζ^13+ι (u 3*v 11+u 4*v 10+u 5*v 9+u 6*v 8+u 7*v 7+u 8*v 6+u 9*v 5+u 10*v 4+u 11*v 3)*ζ^14+ι (u 4*v 11+u 5*v 10+u 6*v 9+u 7*v 8+u 8*v 7+u 9*v 6+u 10*v 5+u 11*v 4)*ζ^15+ι (u 5*v 11+u 6*v 10+u 7*v 9+u 8*v 8+u 9*v 7+u 10*v 6+u 11*v 5)*ζ^16+ι (u 6*v 11+u 7*v 10+u 8*v 9+u 9*v 8+u 10*v 7+u 11*v 6)*ζ^17+ι (u 7*v 11+u 8*v 10+u 9*v 9+u 10*v 8+u 11*v 7)*ζ^18+ι (u 8*v 11+u 9*v 10+u 10*v 9+u 11*v 8)*ζ^19+ι (u 9*v 11+u 10*v 10+u 11*v 9)*ζ^20+ι (u 10*v 11+u 11*v 10)*ζ^21+ι (u 11*v 11)*ζ^22=_
      simp only [phi13Eval,map_add,map_mul]
      ring

theorem phi13Word_one (ι : ZMod 2 →+* K) (ζ : K) : phi13WordVal ι ζ 1=1 := by
  change ι (1)+ι (0)*ζ+ι (0)*ζ^2+ι (0)*ζ^3+ι (0)*ζ^4+ι (0)*ζ^5+ι (0)*ζ^6+ι (0)*ζ^7+ι (0)*ζ^8+ι (0)*ζ^9+ι (0)*ζ^10+ι (0)*ζ^11=1
  simp

theorem phi13_add_words (ι : ZMod 2 →+* K) (ζ : K) (a b c : ℕ)
    (h : ∀ i : Fin 12, phi13Decode c i=(phi13Decode a+phi13Decode b) i) :
    phi13WordVal ι ζ a+phi13WordVal ι ζ b=phi13WordVal ι ζ c := by
  unfold phi13WordVal
  rw [←phi13_eval_add,←funext h]

theorem phi13_mul_words [CharP K 2] (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) (a b c : ℕ)
    (h : ∀ i : Fin 12, phi13Decode c i=phi13Mul (phi13Decode a) (phi13Decode b) i) :
    phi13WordVal ι ζ a*phi13WordVal ι ζ b=phi13WordVal ι ζ c := by
  unfold phi13WordVal
  rw [←phi13_eval_mul ι ζ hζ,←funext h]

theorem phi13_ne_words [CharP K 2] (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) (a b c t : ℕ)
    (hadd : ∀ i : Fin 12, phi13Decode c i=(phi13Decode a+phi13Decode b) i)
    (hmul : ∀ i : Fin 12, phi13Decode 1 i=phi13Mul (phi13Decode c) (phi13Decode t) i) :
    phi13WordVal ι ζ a≠phi13WordVal ι ζ b := by
  intro he
  have hz := phi13_add_words ι ζ a b c hadd
  rw [he,CharTwo.add_self_eq_zero] at hz
  have h1 := phi13_mul_words ι ζ hζ c t 1 hmul
  rw [←hz,zero_mul,phi13Word_one] at h1
  exact zero_ne_one h1

end MathFleet.W23.A401119
