import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.ThirtySixTransport
import Mathlib

namespace MathFleet.W23.A401119

section



def phi13Mul (u v : Fin 12 → ZMod 2) : Fin 12 → ZMod 2 :=
  let c:=phi13Convolution u v
  ![c 0+c 12+c 13, c 1+c 12+c 14, c 2+c 12+c 15, c 3+c 12+c 16, c 4+c 12+c 17, c 5+c 12+c 18, c 6+c 12+c 19, c 7+c 12+c 20, c 8+c 12+c 21, c 9+c 12+c 22, c 10+c 12, c 11+c 12]

end

section

variable {K : Type*} [Field K]

def phi13Eval (ι : ZMod 2 →+* K) (ζ : K) (v : Fin 12 → ZMod 2) : K :=
  ι (v 0)+ι (v 1)*ζ+ι (v 2)*ζ^2+ι (v 3)*ζ^3+ι (v 4)*ζ^4+ι (v 5)*ζ^5+ι (v 6)*ζ^6+ι (v 7)*ζ^7+ι (v 8)*ζ^8+ι (v 9)*ζ^9+ι (v 10)*ζ^10+ι (v 11)*ζ^11

def phi13WordVal (ι : ZMod 2 →+* K) (ζ : K) (a : ℕ) : K := phi13Eval ι ζ (phi13Decode a)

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

theorem phi13_mul_words [CharP K 2] (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) (a b c : ℕ)
    (h : ∀ i : Fin 12, phi13Decode c i=phi13Mul (phi13Decode a) (phi13Decode b) i) :
    phi13WordVal ι ζ a*phi13WordVal ι ζ b=phi13WordVal ι ζ c := by
  unfold phi13WordVal
  rw [←phi13_eval_mul ι ζ hζ,←funext h]

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem descent_word_chain {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11)
    {y : K} {m n a b : ℕ} (c : ℕ)
    (hm : y^m=phi13WordVal ι ζ a) (hn : y^n=phi13WordVal ι ζ b)
    (hc : ∀ i : Fin 12, phi13Decode c i = phi13Mul (phi13Decode a) (phi13Decode b) i) :
    y^(m+n)=phi13WordVal ι ζ c := by
  rw [pow_add,hm,hn]
  exact phi13_mul_words ι ζ hζ a b c hc

end

section

variable {K : Type*} [Field K]

theorem phi13Word_one (ι : ZMod 2 →+* K) (ζ : K) : phi13WordVal ι ζ 1=1 := by
  change ι (1)+ι (0)*ζ+ι (0)*ζ^2+ι (0)*ζ^3+ι (0)*ζ^4+ι (0)*ζ^5+ι (0)*ζ^6+ι (0)*ζ^7+ι (0)*ζ^8+ι (0)*ζ^9+ι (0)*ζ^10+ι (0)*ζ^11=1
  simp

theorem phi13_eval_add (ι : ZMod 2 →+* K) (ζ : K) (u v : Fin 12 → ZMod 2) :
    phi13Eval ι ζ (u+v)=phi13Eval ι ζ u+phi13Eval ι ζ v := by
  simp only [phi13Eval, Pi.add_apply, map_add]
  ring

theorem phi13_add_words (ι : ZMod 2 →+* K) (ζ : K) (a b c : ℕ)
    (h : ∀ i : Fin 12, phi13Decode c i=(phi13Decode a+phi13Decode b) i) :
    phi13WordVal ι ζ a+phi13WordVal ι ζ b=phi13WordVal ι ζ c := by
  unfold phi13WordVal
  rw [←phi13_eval_add,←funext h]

end

section

variable {K : Type*} [Field K] [CharP K 2]

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_101 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^101+x^101)^16 = (x+1)^101+x^101 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 686+1 = V 687 := by
    rw [← hone]
    exact phi13_add_words ι ζ 686 1 687 (by decide +kernel)
  have p686_1 : (V 686) ^ 1 = V 686 := pow_one _
  have p686_2 : (V 686) ^ 2 = V 1142 := descent_word_chain ι hζ 1142 p686_1 p686_1 (by decide +kernel)
  have p686_3 : (V 686) ^ 3 = V 791 := descent_word_chain ι hζ 791 p686_2 p686_1 (by decide +kernel)
  have p686_6 : (V 686) ^ 6 = V 317 := descent_word_chain ι hζ 317 p686_3 p686_3 (by decide +kernel)
  have p686_12 : (V 686) ^ 12 = V 1369 := descent_word_chain ι hζ 1369 p686_6 p686_6 (by decide +kernel)
  have p686_24 : (V 686) ^ 24 = V 3638 := descent_word_chain ι hζ 3638 p686_12 p686_12 (by decide +kernel)
  have p686_25 : (V 686) ^ 25 = V 1043 := descent_word_chain ι hζ 1043 p686_24 p686_1 (by decide +kernel)
  have p686_50 : (V 686) ^ 50 = V 389 := descent_word_chain ι hζ 389 p686_25 p686_25 (by decide +kernel)
  have p686_100 : (V 686) ^ 100 = V 27 := descent_word_chain ι hζ 27 p686_50 p686_50 (by decide +kernel)
  have p686_101 : (V 686) ^ 101 = V 1948 := descent_word_chain ι hζ 1948 p686_100 p686_1 (by decide +kernel)
  have p687_1 : (V 687) ^ 1 = V 687 := pow_one _
  have p687_2 : (V 687) ^ 2 = V 1143 := descent_word_chain ι hζ 1143 p687_1 p687_1 (by decide +kernel)
  have p687_3 : (V 687) ^ 3 = V 1486 := descent_word_chain ι hζ 1486 p687_2 p687_1 (by decide +kernel)
  have p687_6 : (V 687) ^ 6 = V 3873 := descent_word_chain ι hζ 3873 p687_3 p687_3 (by decide +kernel)
  have p687_12 : (V 687) ^ 12 = V 1705 := descent_word_chain ι hζ 1705 p687_6 p687_6 (by decide +kernel)
  have p687_24 : (V 687) ^ 24 = V 1251 := descent_word_chain ι hζ 1251 p687_12 p687_12 (by decide +kernel)
  have p687_25 : (V 687) ^ 25 = V 3574 := descent_word_chain ι hζ 3574 p687_24 p687_1 (by decide +kernel)
  have p687_50 : (V 687) ^ 50 = V 2145 := descent_word_chain ι hζ 2145 p687_25 p687_25 (by decide +kernel)
  have p687_100 : (V 687) ^ 100 = V 2558 := descent_word_chain ι hζ 2558 p687_50 p687_50 (by decide +kernel)
  have p687_101 : (V 687) ^ 101 = V 3704 := descent_word_chain ι hζ 3704 p687_100 p687_1 (by decide +kernel)
  have p686_4 : (V 686) ^ 4 = V 2667 := descent_word_chain ι hζ 2667 p686_2 p686_2 (by decide +kernel)
  have p686_8 : (V 686) ^ 8 = V 2458 := descent_word_chain ι hζ 2458 p686_4 p686_4 (by decide +kernel)
  have p686_16 : (V 686) ^ 16 = V 846 := descent_word_chain ι hζ 846 p686_8 p686_8 (by decide +kernel)
  have p2532_1 : (V 2532) ^ 1 = V 2532 := pow_one _
  have p2532_2 : (V 2532) ^ 2 = V 2533 := descent_word_chain ι hζ 2533 p2532_1 p2532_1 (by decide +kernel)
  have p2532_4 : (V 2532) ^ 4 = V 2532 := descent_word_chain ι hζ 2532 p2532_2 p2532_2 (by decide +kernel)
  have p2532_8 : (V 2532) ^ 8 = V 2533 := descent_word_chain ι hζ 2533 p2532_4 p2532_4 (by decide +kernel)
  have p2532_16 : (V 2532) ^ 16 = V 2532 := descent_word_chain ι hζ 2532 p2532_8 p2532_8 (by decide +kernel)
  have hD : (V 686+1)^101 + (V 686)^101 = V 2532 := by
    rw [hp,p687_101,p686_101]
    exact phi13_add_words ι ζ 3704 1948 2532 (by decide +kernel)
  refine ⟨V 686,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 846 686 480 (by decide +kernel)
    change V 846 + V 686 = V 480 at hz
    rw [← p686_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 480 529 1 (by decide +kernel)
    change V 480 * V 529 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    exact p2532_16

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_157 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^157+x^157)^16 = (x+1)^157+x^157 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 3656+1 = V 3657 := by
    rw [← hone]
    exact phi13_add_words ι ζ 3656 1 3657 (by decide +kernel)
  have p3656_1 : (V 3656) ^ 1 = V 3656 := pow_one _
  have p3656_2 : (V 3656) ^ 2 = V 3359 := descent_word_chain ι hζ 3359 p3656_1 p3656_1 (by decide +kernel)
  have p3656_4 : (V 3656) ^ 4 = V 989 := descent_word_chain ι hζ 989 p3656_2 p3656_2 (by decide +kernel)
  have p3656_8 : (V 3656) ^ 8 = V 3716 := descent_word_chain ι hζ 3716 p3656_4 p3656_4 (by decide +kernel)
  have p3656_9 : (V 3656) ^ 9 = V 4007 := descent_word_chain ι hζ 4007 p3656_8 p3656_1 (by decide +kernel)
  have p3656_18 : (V 3656) ^ 18 = V 1727 := descent_word_chain ι hζ 1727 p3656_9 p3656_9 (by decide +kernel)
  have p3656_19 : (V 3656) ^ 19 = V 295 := descent_word_chain ι hζ 295 p3656_18 p3656_1 (by decide +kernel)
  have p3656_38 : (V 3656) ^ 38 = V 1053 := descent_word_chain ι hζ 1053 p3656_19 p3656_19 (by decide +kernel)
  have p3656_39 : (V 3656) ^ 39 = V 100 := descent_word_chain ι hζ 100 p3656_38 p3656_1 (by decide +kernel)
  have p3656_78 : (V 3656) ^ 78 = V 3055 := descent_word_chain ι hζ 3055 p3656_39 p3656_39 (by decide +kernel)
  have p3656_156 : (V 3656) ^ 156 = V 2432 := descent_word_chain ι hζ 2432 p3656_78 p3656_78 (by decide +kernel)
  have p3656_157 : (V 3656) ^ 157 = V 4057 := descent_word_chain ι hζ 4057 p3656_156 p3656_1 (by decide +kernel)
  have p3657_1 : (V 3657) ^ 1 = V 3657 := pow_one _
  have p3657_2 : (V 3657) ^ 2 = V 3358 := descent_word_chain ι hζ 3358 p3657_1 p3657_1 (by decide +kernel)
  have p3657_4 : (V 3657) ^ 4 = V 988 := descent_word_chain ι hζ 988 p3657_2 p3657_2 (by decide +kernel)
  have p3657_8 : (V 3657) ^ 8 = V 3717 := descent_word_chain ι hζ 3717 p3657_4 p3657_4 (by decide +kernel)
  have p3657_9 : (V 3657) ^ 9 = V 3946 := descent_word_chain ι hζ 3946 p3657_8 p3657_1 (by decide +kernel)
  have p3657_18 : (V 3657) ^ 18 = V 2323 := descent_word_chain ι hζ 2323 p3657_9 p3657_9 (by decide +kernel)
  have p3657_19 : (V 3657) ^ 19 = V 2899 := descent_word_chain ι hζ 2899 p3657_18 p3657_1 (by decide +kernel)
  have p3657_38 : (V 3657) ^ 38 = V 3282 := descent_word_chain ι hζ 3282 p3657_19 p3657_19 (by decide +kernel)
  have p3657_39 : (V 3657) ^ 39 = V 187 := descent_word_chain ι hζ 187 p3657_38 p3657_1 (by decide +kernel)
  have p3657_78 : (V 3657) ^ 78 = V 1351 := descent_word_chain ι hζ 1351 p3657_39 p3657_39 (by decide +kernel)
  have p3657_156 : (V 3657) ^ 156 = V 3938 := descent_word_chain ι hζ 3938 p3657_78 p3657_78 (by decide +kernel)
  have p3657_157 : (V 3657) ^ 157 = V 3538 := descent_word_chain ι hζ 3538 p3657_156 p3657_1 (by decide +kernel)
  have p3656_16 : (V 3656) ^ 16 = V 690 := descent_word_chain ι hζ 690 p3656_8 p3656_8 (by decide +kernel)
  have p523_1 : (V 523) ^ 1 = V 523 := pow_one _
  have p523_2 : (V 523) ^ 2 = V 101 := descent_word_chain ι hζ 101 p523_1 p523_1 (by decide +kernel)
  have p523_4 : (V 523) ^ 4 = V 3054 := descent_word_chain ι hζ 3054 p523_2 p523_2 (by decide +kernel)
  have p523_8 : (V 523) ^ 8 = V 2433 := descent_word_chain ι hζ 2433 p523_4 p523_4 (by decide +kernel)
  have p523_16 : (V 523) ^ 16 = V 523 := descent_word_chain ι hζ 523 p523_8 p523_8 (by decide +kernel)
  have hD : (V 3656+1)^157 + (V 3656)^157 = V 523 := by
    rw [hp,p3657_157,p3656_157]
    exact phi13_add_words ι ζ 3538 4057 523 (by decide +kernel)
  refine ⟨V 3656,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 690 3656 3322 (by decide +kernel)
    change V 690 + V 3656 = V 3322 at hz
    rw [← p3656_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 3322 2846 1 (by decide +kernel)
    change V 3322 * V 2846 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    exact p523_16

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_187 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^187+x^187)^16 = (x+1)^187+x^187 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 2692+1 = V 2693 := by
    rw [← hone]
    exact phi13_add_words ι ζ 2692 1 2693 (by decide +kernel)
  have p2692_1 : (V 2692) ^ 1 = V 2692 := pow_one _
  have p2692_2 : (V 2692) ^ 2 = V 562 := descent_word_chain ι hζ 562 p2692_1 p2692_1 (by decide +kernel)
  have p2692_4 : (V 2692) ^ 4 = V 1316 := descent_word_chain ι hζ 1316 p2692_2 p2692_2 (by decide +kernel)
  have p2692_5 : (V 2692) ^ 5 = V 3999 := descent_word_chain ι hζ 3999 p2692_4 p2692_1 (by decide +kernel)
  have p2692_10 : (V 2692) ^ 10 = V 1023 := descent_word_chain ι hζ 1023 p2692_5 p2692_5 (by decide +kernel)
  have p2692_11 : (V 2692) ^ 11 = V 2380 := descent_word_chain ι hζ 2380 p2692_10 p2692_1 (by decide +kernel)
  have p2692_22 : (V 2692) ^ 22 = V 3495 := descent_word_chain ι hζ 3495 p2692_11 p2692_11 (by decide +kernel)
  have p2692_23 : (V 2692) ^ 23 = V 3943 := descent_word_chain ι hζ 3943 p2692_22 p2692_1 (by decide +kernel)
  have p2692_46 : (V 2692) ^ 46 = V 2370 := descent_word_chain ι hζ 2370 p2692_23 p2692_23 (by decide +kernel)
  have p2692_92 : (V 2692) ^ 92 = V 3571 := descent_word_chain ι hζ 3571 p2692_46 p2692_46 (by decide +kernel)
  have p2692_93 : (V 2692) ^ 93 = V 3110 := descent_word_chain ι hζ 3110 p2692_92 p2692_1 (by decide +kernel)
  have p2692_186 : (V 2692) ^ 186 = V 1684 := descent_word_chain ι hζ 1684 p2692_93 p2692_93 (by decide +kernel)
  have p2692_187 : (V 2692) ^ 187 = V 1657 := descent_word_chain ι hζ 1657 p2692_186 p2692_1 (by decide +kernel)
  have p2693_1 : (V 2693) ^ 1 = V 2693 := pow_one _
  have p2693_2 : (V 2693) ^ 2 = V 563 := descent_word_chain ι hζ 563 p2693_1 p2693_1 (by decide +kernel)
  have p2693_4 : (V 2693) ^ 4 = V 1317 := descent_word_chain ι hζ 1317 p2693_2 p2693_2 (by decide +kernel)
  have p2693_5 : (V 2693) ^ 5 = V 62 := descent_word_chain ι hζ 62 p2693_4 p2693_1 (by decide +kernel)
  have p2693_10 : (V 2693) ^ 10 = V 1364 := descent_word_chain ι hζ 1364 p2693_5 p2693_5 (by decide +kernel)
  have p2693_11 : (V 2693) ^ 11 = V 3310 := descent_word_chain ι hζ 3310 p2693_10 p2693_1 (by decide +kernel)
  have p2693_22 : (V 2693) ^ 22 = V 2345 := descent_word_chain ι hζ 2345 p2693_11 p2693_11 (by decide +kernel)
  have p2693_23 : (V 2693) ^ 23 = V 496 := descent_word_chain ι hζ 496 p2693_22 p2693_1 (by decide +kernel)
  have p2693_46 : (V 2693) ^ 46 = V 2805 := descent_word_chain ι hζ 2805 p2693_23 p2693_23 (by decide +kernel)
  have p2693_92 : (V 2693) ^ 92 = V 2252 := descent_word_chain ι hζ 2252 p2693_46 p2693_46 (by decide +kernel)
  have p2693_93 : (V 2693) ^ 93 = V 2206 := descent_word_chain ι hζ 2206 p2693_92 p2693_1 (by decide +kernel)
  have p2693_186 : (V 2693) ^ 186 = V 854 := descent_word_chain ι hζ 854 p2693_93 p2693_93 (by decide +kernel)
  have p2693_187 : (V 2693) ^ 187 = V 1564 := descent_word_chain ι hζ 1564 p2693_186 p2693_1 (by decide +kernel)
  have p2692_8 : (V 2692) ^ 8 = V 1176 := descent_word_chain ι hζ 1176 p2692_4 p2692_4 (by decide +kernel)
  have p2692_16 : (V 2692) ^ 16 = V 450 := descent_word_chain ι hζ 450 p2692_8 p2692_8 (by decide +kernel)
  have p101_1 : (V 101) ^ 1 = V 101 := pow_one _
  have p101_2 : (V 101) ^ 2 = V 3054 := descent_word_chain ι hζ 3054 p101_1 p101_1 (by decide +kernel)
  have p101_4 : (V 101) ^ 4 = V 2433 := descent_word_chain ι hζ 2433 p101_2 p101_2 (by decide +kernel)
  have p101_8 : (V 101) ^ 8 = V 523 := descent_word_chain ι hζ 523 p101_4 p101_4 (by decide +kernel)
  have p101_16 : (V 101) ^ 16 = V 101 := descent_word_chain ι hζ 101 p101_8 p101_8 (by decide +kernel)
  have hD : (V 2692+1)^187 + (V 2692)^187 = V 101 := by
    rw [hp,p2693_187,p2692_187]
    exact phi13_add_words ι ζ 1564 1657 101 (by decide +kernel)
  refine ⟨V 2692,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 450 2692 2886 (by decide +kernel)
    change V 450 + V 2692 = V 2886 at hz
    rw [← p2692_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 2886 1586 1 (by decide +kernel)
    change V 2886 * V 1586 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    exact p101_16

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_251 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^251+x^251)^16 = (x+1)^251+x^251 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 686+1 = V 687 := by
    rw [← hone]
    exact phi13_add_words ι ζ 686 1 687 (by decide +kernel)
  have p686_1 : (V 686) ^ 1 = V 686 := pow_one _
  have p686_2 : (V 686) ^ 2 = V 1142 := descent_word_chain ι hζ 1142 p686_1 p686_1 (by decide +kernel)
  have p686_3 : (V 686) ^ 3 = V 791 := descent_word_chain ι hζ 791 p686_2 p686_1 (by decide +kernel)
  have p686_6 : (V 686) ^ 6 = V 317 := descent_word_chain ι hζ 317 p686_3 p686_3 (by decide +kernel)
  have p686_7 : (V 686) ^ 7 = V 3152 := descent_word_chain ι hζ 3152 p686_6 p686_1 (by decide +kernel)
  have p686_14 : (V 686) ^ 14 = V 3199 := descent_word_chain ι hζ 3199 p686_7 p686_7 (by decide +kernel)
  have p686_15 : (V 686) ^ 15 = V 1122 := descent_word_chain ι hζ 1122 p686_14 p686_1 (by decide +kernel)
  have p686_30 : (V 686) ^ 30 = V 2939 := descent_word_chain ι hζ 2939 p686_15 p686_15 (by decide +kernel)
  have p686_31 : (V 686) ^ 31 = V 1200 := descent_word_chain ι hζ 1200 p686_30 p686_1 (by decide +kernel)
  have p686_62 : (V 686) ^ 62 = V 1410 := descent_word_chain ι hζ 1410 p686_31 p686_31 (by decide +kernel)
  have p686_124 : (V 686) ^ 124 = V 142 := descent_word_chain ι hζ 142 p686_62 p686_62 (by decide +kernel)
  have p686_125 : (V 686) ^ 125 = V 3486 := descent_word_chain ι hζ 3486 p686_124 p686_1 (by decide +kernel)
  have p686_250 : (V 686) ^ 250 = V 990 := descent_word_chain ι hζ 990 p686_125 p686_125 (by decide +kernel)
  have p686_251 : (V 686) ^ 251 = V 314 := descent_word_chain ι hζ 314 p686_250 p686_1 (by decide +kernel)
  have p687_1 : (V 687) ^ 1 = V 687 := pow_one _
  have p687_2 : (V 687) ^ 2 = V 1143 := descent_word_chain ι hζ 1143 p687_1 p687_1 (by decide +kernel)
  have p687_3 : (V 687) ^ 3 = V 1486 := descent_word_chain ι hζ 1486 p687_2 p687_1 (by decide +kernel)
  have p687_6 : (V 687) ^ 6 = V 3873 := descent_word_chain ι hζ 3873 p687_3 p687_3 (by decide +kernel)
  have p687_7 : (V 687) ^ 7 = V 652 := descent_word_chain ι hζ 652 p687_6 p687_1 (by decide +kernel)
  have p687_14 : (V 687) ^ 14 = V 114 := descent_word_chain ι hζ 114 p687_7 p687_7 (by decide +kernel)
  have p687_15 : (V 687) ^ 15 = V 3703 := descent_word_chain ι hζ 3703 p687_14 p687_1 (by decide +kernel)
  have p687_30 : (V 687) ^ 30 = V 2122 := descent_word_chain ι hζ 2122 p687_15 p687_15 (by decide +kernel)
  have p687_31 : (V 687) ^ 31 = V 840 := descent_word_chain ι hζ 840 p687_30 p687_1 (by decide +kernel)
  have p687_62 : (V 687) ^ 62 = V 3991 := descent_word_chain ι hζ 3991 p687_31 p687_31 (by decide +kernel)
  have p687_124 : (V 687) ^ 124 = V 959 := descent_word_chain ι hζ 959 p687_62 p687_62 (by decide +kernel)
  have p687_125 : (V 687) ^ 125 = V 403 := descent_word_chain ι hζ 403 p687_124 p687_1 (by decide +kernel)
  have p687_250 : (V 687) ^ 250 = V 271 := descent_word_chain ι hζ 271 p687_125 p687_125 (by decide +kernel)
  have p687_251 : (V 687) ^ 251 = V 2271 := descent_word_chain ι hζ 2271 p687_250 p687_1 (by decide +kernel)
  have p686_4 : (V 686) ^ 4 = V 2667 := descent_word_chain ι hζ 2667 p686_2 p686_2 (by decide +kernel)
  have p686_8 : (V 686) ^ 8 = V 2458 := descent_word_chain ι hζ 2458 p686_4 p686_4 (by decide +kernel)
  have p686_16 : (V 686) ^ 16 = V 846 := descent_word_chain ι hζ 846 p686_8 p686_8 (by decide +kernel)
  have p2533_1 : (V 2533) ^ 1 = V 2533 := pow_one _
  have p2533_2 : (V 2533) ^ 2 = V 2532 := descent_word_chain ι hζ 2532 p2533_1 p2533_1 (by decide +kernel)
  have p2533_4 : (V 2533) ^ 4 = V 2533 := descent_word_chain ι hζ 2533 p2533_2 p2533_2 (by decide +kernel)
  have p2533_8 : (V 2533) ^ 8 = V 2532 := descent_word_chain ι hζ 2532 p2533_4 p2533_4 (by decide +kernel)
  have p2533_16 : (V 2533) ^ 16 = V 2533 := descent_word_chain ι hζ 2533 p2533_8 p2533_8 (by decide +kernel)
  have hD : (V 686+1)^251 + (V 686)^251 = V 2533 := by
    rw [hp,p687_251,p686_251]
    exact phi13_add_words ι ζ 2271 314 2533 (by decide +kernel)
  refine ⟨V 686,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 846 686 480 (by decide +kernel)
    change V 846 + V 686 = V 480 at hz
    rw [← p686_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 480 529 1 (by decide +kernel)
    change V 480 * V 529 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    exact p2533_16

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_283 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^283+x^283)^16 = (x+1)^283+x^283 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 190+1 = V 191 := by
    rw [← hone]
    exact phi13_add_words ι ζ 190 1 191 (by decide +kernel)
  have p190_1 : (V 190) ^ 1 = V 190 := pow_one _
  have p190_2 : (V 190) ^ 2 = V 1366 := descent_word_chain ι hζ 1366 p190_1 p190_1 (by decide +kernel)
  have p190_4 : (V 190) ^ 4 = V 3683 := descent_word_chain ι hζ 3683 p190_2 p190_2 (by decide +kernel)
  have p190_8 : (V 190) ^ 8 = V 2394 := descent_word_chain ι hζ 2394 p190_4 p190_4 (by decide +kernel)
  have p190_16 : (V 190) ^ 16 = V 3251 := descent_word_chain ι hζ 3251 p190_8 p190_8 (by decide +kernel)
  have p190_17 : (V 190) ^ 17 = V 2776 := descent_word_chain ι hζ 2776 p190_16 p190_1 (by decide +kernel)
  have p190_34 : (V 190) ^ 34 = V 3229 := descent_word_chain ι hζ 3229 p190_17 p190_17 (by decide +kernel)
  have p190_35 : (V 190) ^ 35 = V 1171 := descent_word_chain ι hζ 1171 p190_34 p190_1 (by decide +kernel)
  have p190_70 : (V 190) ^ 70 = V 391 := descent_word_chain ι hζ 391 p190_35 p190_35 (by decide +kernel)
  have p190_140 : (V 190) ^ 140 = V 31 := descent_word_chain ι hζ 31 p190_70 p190_70 (by decide +kernel)
  have p190_141 : (V 190) ^ 141 = V 3370 := descent_word_chain ι hζ 3370 p190_140 p190_1 (by decide +kernel)
  have p190_282 : (V 190) ^ 282 = V 1740 := descent_word_chain ι hζ 1740 p190_141 p190_141 (by decide +kernel)
  have p190_283 : (V 190) ^ 283 = V 3176 := descent_word_chain ι hζ 3176 p190_282 p190_1 (by decide +kernel)
  have p191_1 : (V 191) ^ 1 = V 191 := pow_one _
  have p191_2 : (V 191) ^ 2 = V 1367 := descent_word_chain ι hζ 1367 p191_1 p191_1 (by decide +kernel)
  have p191_4 : (V 191) ^ 4 = V 3682 := descent_word_chain ι hζ 3682 p191_2 p191_2 (by decide +kernel)
  have p191_8 : (V 191) ^ 8 = V 2395 := descent_word_chain ι hζ 2395 p191_4 p191_4 (by decide +kernel)
  have p191_16 : (V 191) ^ 16 = V 3250 := descent_word_chain ι hζ 3250 p191_8 p191_8 (by decide +kernel)
  have p191_17 : (V 191) ^ 17 = V 1748 := descent_word_chain ι hζ 1748 p191_16 p191_1 (by decide +kernel)
  have p191_34 : (V 191) ^ 34 = V 3661 := descent_word_chain ι hζ 3661 p191_17 p191_17 (by decide +kernel)
  have p191_35 : (V 191) ^ 35 = V 3510 := descent_word_chain ι hζ 3510 p191_34 p191_1 (by decide +kernel)
  have p191_70 : (V 191) ^ 70 = V 1950 := descent_word_chain ι hζ 1950 p191_35 p191_35 (by decide +kernel)
  have p191_140 : (V 191) ^ 140 = V 510 := descent_word_chain ι hζ 510 p191_70 p191_70 (by decide +kernel)
  have p191_141 : (V 191) ^ 141 = V 2771 := descent_word_chain ι hζ 2771 p191_140 p191_1 (by decide +kernel)
  have p191_282 : (V 191) ^ 282 = V 3288 := descent_word_chain ι hζ 3288 p191_141 p191_141 (by decide +kernel)
  have p191_283 : (V 191) ^ 283 = V 1420 := descent_word_chain ι hζ 1420 p191_282 p191_1 (by decide +kernel)
  have p2532_1 : (V 2532) ^ 1 = V 2532 := pow_one _
  have p2532_2 : (V 2532) ^ 2 = V 2533 := descent_word_chain ι hζ 2533 p2532_1 p2532_1 (by decide +kernel)
  have p2532_4 : (V 2532) ^ 4 = V 2532 := descent_word_chain ι hζ 2532 p2532_2 p2532_2 (by decide +kernel)
  have p2532_8 : (V 2532) ^ 8 = V 2533 := descent_word_chain ι hζ 2533 p2532_4 p2532_4 (by decide +kernel)
  have p2532_16 : (V 2532) ^ 16 = V 2532 := descent_word_chain ι hζ 2532 p2532_8 p2532_8 (by decide +kernel)
  have hD : (V 190+1)^283 + (V 190)^283 = V 2532 := by
    rw [hp,p191_283,p190_283]
    exact phi13_add_words ι ζ 1420 3176 2532 (by decide +kernel)
  refine ⟨V 190,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 3251 190 3085 (by decide +kernel)
    change V 3251 + V 190 = V 3085 at hz
    rw [← p190_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 3085 720 1 (by decide +kernel)
    change V 3085 * V 720 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    exact p2532_16

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_367 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^367+x^367)^16 = (x+1)^367+x^367 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 190+1 = V 191 := by
    rw [← hone]
    exact phi13_add_words ι ζ 190 1 191 (by decide +kernel)
  have p190_1 : (V 190) ^ 1 = V 190 := pow_one _
  have p190_2 : (V 190) ^ 2 = V 1366 := descent_word_chain ι hζ 1366 p190_1 p190_1 (by decide +kernel)
  have p190_4 : (V 190) ^ 4 = V 3683 := descent_word_chain ι hζ 3683 p190_2 p190_2 (by decide +kernel)
  have p190_5 : (V 190) ^ 5 = V 3504 := descent_word_chain ι hζ 3504 p190_4 p190_1 (by decide +kernel)
  have p190_10 : (V 190) ^ 10 = V 1930 := descent_word_chain ι hζ 1930 p190_5 p190_5 (by decide +kernel)
  have p190_11 : (V 190) ^ 11 = V 407 := descent_word_chain ι hζ 407 p190_10 p190_1 (by decide +kernel)
  have p190_22 : (V 190) ^ 22 = V 287 := descent_word_chain ι hζ 287 p190_11 p190_11 (by decide +kernel)
  have p190_44 : (V 190) ^ 44 = V 349 := descent_word_chain ι hζ 349 p190_22 p190_22 (by decide +kernel)
  have p190_45 : (V 190) ^ 45 = V 557 := descent_word_chain ι hζ 557 p190_44 p190_1 (by decide +kernel)
  have p190_90 : (V 190) ^ 90 = V 1137 := descent_word_chain ι hζ 1137 p190_45 p190_45 (by decide +kernel)
  have p190_91 : (V 190) ^ 91 = V 2824 := descent_word_chain ι hζ 2824 p190_90 p190_1 (by decide +kernel)
  have p190_182 : (V 190) ^ 182 = V 616 := descent_word_chain ι hζ 616 p190_91 p190_91 (by decide +kernel)
  have p190_183 : (V 190) ^ 183 = V 442 := descent_word_chain ι hζ 442 p190_182 p190_1 (by decide +kernel)
  have p190_366 : (V 190) ^ 366 = V 1358 := descent_word_chain ι hζ 1358 p190_183 p190_183 (by decide +kernel)
  have p190_367 : (V 190) ^ 367 = V 4071 := descent_word_chain ι hζ 4071 p190_366 p190_1 (by decide +kernel)
  have p191_1 : (V 191) ^ 1 = V 191 := pow_one _
  have p191_2 : (V 191) ^ 2 = V 1367 := descent_word_chain ι hζ 1367 p191_1 p191_1 (by decide +kernel)
  have p191_4 : (V 191) ^ 4 = V 3682 := descent_word_chain ι hζ 3682 p191_2 p191_2 (by decide +kernel)
  have p191_5 : (V 191) ^ 5 = V 876 := descent_word_chain ι hζ 876 p191_4 p191_1 (by decide +kernel)
  have p191_10 : (V 191) ^ 10 = V 2951 := descent_word_chain ι hζ 2951 p191_5 p191_5 (by decide +kernel)
  have p191_11 : (V 191) ^ 11 = V 1438 := descent_word_chain ι hζ 1438 p191_10 p191_1 (by decide +kernel)
  have p191_22 : (V 191) ^ 22 = V 478 := descent_word_chain ι hζ 478 p191_11 p191_11 (by decide +kernel)
  have p191_44 : (V 191) ^ 44 = V 3745 := descent_word_chain ι hζ 3745 p191_22 p191_22 (by decide +kernel)
  have p191_45 : (V 191) ^ 45 = V 3345 := descent_word_chain ι hζ 3345 p191_44 p191_1 (by decide +kernel)
  have p191_90 : (V 191) ^ 90 = V 905 := descent_word_chain ι hζ 905 p191_45 p191_45 (by decide +kernel)
  have p191_91 : (V 191) ^ 91 = V 1076 := descent_word_chain ι hζ 1076 p191_90 p191_1 (by decide +kernel)
  have p191_182 : (V 191) ^ 182 = V 1424 := descent_word_chain ι hζ 1424 p191_91 p191_91 (by decide +kernel)
  have p191_183 : (V 191) ^ 183 = V 2207 := descent_word_chain ι hζ 2207 p191_182 p191_1 (by decide +kernel)
  have p191_366 : (V 191) ^ 366 = V 855 := descent_word_chain ι hζ 855 p191_183 p191_183 (by decide +kernel)
  have p191_367 : (V 191) ^ 367 = V 1538 := descent_word_chain ι hζ 1538 p191_366 p191_1 (by decide +kernel)
  have p190_8 : (V 190) ^ 8 = V 2394 := descent_word_chain ι hζ 2394 p190_4 p190_4 (by decide +kernel)
  have p190_16 : (V 190) ^ 16 = V 3251 := descent_word_chain ι hζ 3251 p190_8 p190_8 (by decide +kernel)
  have p2533_1 : (V 2533) ^ 1 = V 2533 := pow_one _
  have p2533_2 : (V 2533) ^ 2 = V 2532 := descent_word_chain ι hζ 2532 p2533_1 p2533_1 (by decide +kernel)
  have p2533_4 : (V 2533) ^ 4 = V 2533 := descent_word_chain ι hζ 2533 p2533_2 p2533_2 (by decide +kernel)
  have p2533_8 : (V 2533) ^ 8 = V 2532 := descent_word_chain ι hζ 2532 p2533_4 p2533_4 (by decide +kernel)
  have p2533_16 : (V 2533) ^ 16 = V 2533 := descent_word_chain ι hζ 2533 p2533_8 p2533_8 (by decide +kernel)
  have hD : (V 190+1)^367 + (V 190)^367 = V 2533 := by
    rw [hp,p191_367,p190_367]
    exact phi13_add_words ι ζ 1538 4071 2533 (by decide +kernel)
  refine ⟨V 190,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 3251 190 3085 (by decide +kernel)
    change V 3251 + V 190 = V 3085 at hz
    rw [← p190_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 3085 720 1 (by decide +kernel)
    change V 3085 * V 720 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    exact p2533_16

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_397 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^397+x^397)^16 = (x+1)^397+x^397 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 832+1 = V 833 := by
    rw [← hone]
    exact phi13_add_words ι ζ 832 1 833 (by decide +kernel)
  have p832_1 : (V 832) ^ 1 = V 832 := pow_one _
  have p832_2 : (V 832) ^ 2 = V 4055 := descent_word_chain ι hζ 4055 p832_1 p832_1 (by decide +kernel)
  have p832_3 : (V 832) ^ 3 = V 3164 := descent_word_chain ι hζ 3164 p832_2 p832_1 (by decide +kernel)
  have p832_6 : (V 832) ^ 6 = V 3119 := descent_word_chain ι hζ 3119 p832_3 p832_3 (by decide +kernel)
  have p832_12 : (V 832) ^ 12 = V 1749 := descent_word_chain ι hζ 1749 p832_6 p832_6 (by decide +kernel)
  have p832_24 : (V 832) ^ 24 = V 3660 := descent_word_chain ι hζ 3660 p832_12 p832_12 (by decide +kernel)
  have p832_48 : (V 832) ^ 48 = V 3343 := descent_word_chain ι hζ 3343 p832_24 p832_24 (by decide +kernel)
  have p832_49 : (V 832) ^ 49 = V 3485 := descent_word_chain ι hζ 3485 p832_48 p832_1 (by decide +kernel)
  have p832_98 : (V 832) ^ 98 = V 987 := descent_word_chain ι hζ 987 p832_49 p832_49 (by decide +kernel)
  have p832_99 : (V 832) ^ 99 = V 1051 := descent_word_chain ι hζ 1051 p832_98 p832_1 (by decide +kernel)
  have p832_198 : (V 832) ^ 198 = V 453 := descent_word_chain ι hζ 453 p832_99 p832_99 (by decide +kernel)
  have p832_396 : (V 832) ^ 396 = V 4068 := descent_word_chain ι hζ 4068 p832_198 p832_198 (by decide +kernel)
  have p832_397 : (V 832) ^ 397 = V 2657 := descent_word_chain ι hζ 2657 p832_396 p832_1 (by decide +kernel)
  have p833_1 : (V 833) ^ 1 = V 833 := pow_one _
  have p833_2 : (V 833) ^ 2 = V 4054 := descent_word_chain ι hζ 4054 p833_1 p833_1 (by decide +kernel)
  have p833_3 : (V 833) ^ 3 = V 202 := descent_word_chain ι hζ 202 p833_2 p833_1 (by decide +kernel)
  have p833_6 : (V 833) ^ 6 = V 4025 := descent_word_chain ι hζ 4025 p833_3 p833_3 (by decide +kernel)
  have p833_12 : (V 833) ^ 12 = V 2027 := descent_word_chain ι hζ 2027 p833_6 p833_6 (by decide +kernel)
  have p833_24 : (V 833) ^ 24 = V 2832 := descent_word_chain ι hζ 2832 p833_12 p833_12 (by decide +kernel)
  have p833_48 : (V 833) ^ 48 = V 808 := descent_word_chain ι hζ 808 p833_24 p833_24 (by decide +kernel)
  have p833_49 : (V 833) ^ 49 = V 3834 := descent_word_chain ι hζ 3834 p833_48 p833_1 (by decide +kernel)
  have p833_98 : (V 833) ^ 98 = V 2073 := descent_word_chain ι hζ 2073 p833_49 p833_49 (by decide +kernel)
  have p833_99 : (V 833) ^ 99 = V 1416 := descent_word_chain ι hζ 1416 p833_98 p833_1 (by decide +kernel)
  have p833_198 : (V 833) ^ 198 = V 202 := descent_word_chain ι hζ 202 p833_99 p833_99 (by decide +kernel)
  have p833_396 : (V 833) ^ 396 = V 4025 := descent_word_chain ι hζ 4025 p833_198 p833_198 (by decide +kernel)
  have p833_397 : (V 833) ^ 397 = V 2656 := descent_word_chain ι hζ 2656 p833_396 p833_1 (by decide +kernel)
  have p832_4 : (V 832) ^ 4 = V 3136 := descent_word_chain ι hζ 3136 p832_2 p832_2 (by decide +kernel)
  have p832_8 : (V 832) ^ 8 = V 3455 := descent_word_chain ι hζ 3455 p832_4 p832_4 (by decide +kernel)
  have p832_16 : (V 832) ^ 16 = V 2082 := descent_word_chain ι hζ 2082 p832_8 p832_8 (by decide +kernel)
  have hD : (V 832+1)^397 + (V 832)^397 = V 1 := by
    rw [hp,p833_397,p832_397]
    exact phi13_add_words ι ζ 2656 2657 1 (by decide +kernel)
  refine ⟨V 832,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 2082 832 2914 (by decide +kernel)
    change V 2082 + V 832 = V 2914 at hz
    rw [← p832_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 2914 3966 1 (by decide +kernel)
    change V 2914 * V 3966 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    rw [hone,one_pow]

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_41 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^41+x^41)^16 = (x+1)^41+x^41 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 686+1 = V 687 := by
    rw [← hone]
    exact phi13_add_words ι ζ 686 1 687 (by decide +kernel)
  have p686_1 : (V 686) ^ 1 = V 686 := pow_one _
  have p686_2 : (V 686) ^ 2 = V 1142 := descent_word_chain ι hζ 1142 p686_1 p686_1 (by decide +kernel)
  have p686_4 : (V 686) ^ 4 = V 2667 := descent_word_chain ι hζ 2667 p686_2 p686_2 (by decide +kernel)
  have p686_5 : (V 686) ^ 5 = V 68 := descent_word_chain ι hζ 68 p686_4 p686_1 (by decide +kernel)
  have p686_10 : (V 686) ^ 10 = V 4079 := descent_word_chain ι hζ 4079 p686_5 p686_5 (by decide +kernel)
  have p686_20 : (V 686) ^ 20 = V 2304 := descent_word_chain ι hζ 2304 p686_10 p686_10 (by decide +kernel)
  have p686_40 : (V 686) ^ 40 = V 520 := descent_word_chain ι hζ 520 p686_20 p686_20 (by decide +kernel)
  have p686_41 : (V 686) ^ 41 = V 2394 := descent_word_chain ι hζ 2394 p686_40 p686_1 (by decide +kernel)
  have p687_1 : (V 687) ^ 1 = V 687 := pow_one _
  have p687_2 : (V 687) ^ 2 = V 1143 := descent_word_chain ι hζ 1143 p687_1 p687_1 (by decide +kernel)
  have p687_4 : (V 687) ^ 4 = V 2666 := descent_word_chain ι hζ 2666 p687_2 p687_2 (by decide +kernel)
  have p687_5 : (V 687) ^ 5 = V 2176 := descent_word_chain ι hζ 2176 p687_4 p687_1 (by decide +kernel)
  have p687_10 : (V 687) ^ 10 = V 514 := descent_word_chain ι hζ 514 p687_5 p687_5 (by decide +kernel)
  have p687_20 : (V 687) ^ 20 = V 36 := descent_word_chain ι hζ 36 p687_10 p687_10 (by decide +kernel)
  have p687_40 : (V 687) ^ 40 = V 1040 := descent_word_chain ι hζ 1040 p687_20 p687_20 (by decide +kernel)
  have p687_41 : (V 687) ^ 41 = V 2395 := descent_word_chain ι hζ 2395 p687_40 p687_1 (by decide +kernel)
  have p686_8 : (V 686) ^ 8 = V 2458 := descent_word_chain ι hζ 2458 p686_4 p686_4 (by decide +kernel)
  have p686_16 : (V 686) ^ 16 = V 846 := descent_word_chain ι hζ 846 p686_8 p686_8 (by decide +kernel)
  have hD : (V 686+1)^41 + (V 686)^41 = V 1 := by
    rw [hp,p687_41,p686_41]
    exact phi13_add_words ι ζ 2395 2394 1 (by decide +kernel)
  refine ⟨V 686,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 846 686 480 (by decide +kernel)
    change V 846 + V 686 = V 480 at hz
    rw [← p686_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 480 529 1 (by decide +kernel)
    change V 480 * V 529 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    rw [hone,one_pow]

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_671 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^671+x^671)^16 = (x+1)^671+x^671 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 3608+1 = V 3609 := by
    rw [← hone]
    exact phi13_add_words ι ζ 3608 1 3609 (by decide +kernel)
  have p3608_1 : (V 3608) ^ 1 = V 3608 := pow_one _
  have p3608_2 : (V 3608) ^ 2 = V 992 := descent_word_chain ι hζ 992 p3608_1 p3608_1 (by decide +kernel)
  have p3608_4 : (V 3608) ^ 4 = V 3029 := descent_word_chain ι hζ 3029 p3608_2 p3608_2 (by decide +kernel)
  have p3608_5 : (V 3608) ^ 5 = V 2354 := descent_word_chain ι hζ 2354 p3608_4 p3608_1 (by decide +kernel)
  have p3608_10 : (V 3608) ^ 10 = V 1804 := descent_word_chain ι hζ 1804 p3608_5 p3608_5 (by decide +kernel)
  have p3608_20 : (V 3608) ^ 20 = V 248 := descent_word_chain ι hζ 248 p3608_10 p3608_10 (by decide +kernel)
  have p3608_40 : (V 3608) ^ 40 = V 2749 := descent_word_chain ι hζ 2749 p3608_20 p3608_20 (by decide +kernel)
  have p3608_41 : (V 3608) ^ 41 = V 1171 := descent_word_chain ι hζ 1171 p3608_40 p3608_1 (by decide +kernel)
  have p3608_82 : (V 3608) ^ 82 = V 391 := descent_word_chain ι hζ 391 p3608_41 p3608_41 (by decide +kernel)
  have p3608_83 : (V 3608) ^ 83 = V 510 := descent_word_chain ι hζ 510 p3608_82 p3608_1 (by decide +kernel)
  have p3608_166 : (V 3608) ^ 166 = V 2721 := descent_word_chain ι hζ 2721 p3608_83 p3608_83 (by decide +kernel)
  have p3608_167 : (V 3608) ^ 167 = V 3510 := descent_word_chain ι hζ 3510 p3608_166 p3608_1 (by decide +kernel)
  have p3608_334 : (V 3608) ^ 334 = V 1950 := descent_word_chain ι hζ 1950 p3608_167 p3608_167 (by decide +kernel)
  have p3608_335 : (V 3608) ^ 335 = V 3968 := descent_word_chain ι hζ 3968 p3608_334 p3608_1 (by decide +kernel)
  have p3608_670 : (V 3608) ^ 670 = V 682 := descent_word_chain ι hζ 682 p3608_335 p3608_335 (by decide +kernel)
  have p3608_671 : (V 3608) ^ 671 = V 3291 := descent_word_chain ι hζ 3291 p3608_670 p3608_1 (by decide +kernel)
  have p3609_1 : (V 3609) ^ 1 = V 3609 := pow_one _
  have p3609_2 : (V 3609) ^ 2 = V 993 := descent_word_chain ι hζ 993 p3609_1 p3609_1 (by decide +kernel)
  have p3609_4 : (V 3609) ^ 4 = V 3028 := descent_word_chain ι hζ 3028 p3609_2 p3609_2 (by decide +kernel)
  have p3609_5 : (V 3609) ^ 5 = V 3326 := descent_word_chain ι hζ 3326 p3609_4 p3609_1 (by decide +kernel)
  have p3609_10 : (V 3609) ^ 10 = V 2089 := descent_word_chain ι hζ 2089 p3609_5 p3609_5 (by decide +kernel)
  have p3609_20 : (V 3609) ^ 20 = V 1601 := descent_word_chain ι hζ 1601 p3609_10 p3609_10 (by decide +kernel)
  have p3609_40 : (V 3609) ^ 40 = V 3934 := descent_word_chain ι hζ 3934 p3609_20 p3609_20 (by decide +kernel)
  have p3609_41 : (V 3609) ^ 41 = V 2428 := descent_word_chain ι hζ 2428 p3609_40 p3609_1 (by decide +kernel)
  have p3609_82 : (V 3609) ^ 82 = V 2215 := descent_word_chain ι hζ 2215 p3609_41 p3609_41 (by decide +kernel)
  have p3609_83 : (V 3609) ^ 83 = V 3678 := descent_word_chain ι hζ 3678 p3609_82 p3609_1 (by decide +kernel)
  have p3609_166 : (V 3609) ^ 166 = V 3083 := descent_word_chain ι hζ 3083 p3609_83 p3609_83 (by decide +kernel)
  have p3609_167 : (V 3609) ^ 167 = V 3237 := descent_word_chain ι hζ 3237 p3609_166 p3609_1 (by decide +kernel)
  have p3609_334 : (V 3609) ^ 334 = V 1683 := descent_word_chain ι hζ 1683 p3609_167 p3609_167 (by decide +kernel)
  have p3609_335 : (V 3609) ^ 335 = V 2086 := descent_word_chain ι hζ 2086 p3609_334 p3609_1 (by decide +kernel)
  have p3609_670 : (V 3609) ^ 670 = V 1556 := descent_word_chain ι hζ 1556 p3609_335 p3609_335 (by decide +kernel)
  have p3609_671 : (V 3609) ^ 671 = V 3792 := descent_word_chain ι hζ 3792 p3609_670 p3609_1 (by decide +kernel)
  have p3608_8 : (V 3608) ^ 8 = V 3268 := descent_word_chain ι hζ 3268 p3608_4 p3608_4 (by decide +kernel)
  have p3608_16 : (V 3608) ^ 16 = V 3437 := descent_word_chain ι hζ 3437 p3608_8 p3608_8 (by decide +kernel)
  have p523_1 : (V 523) ^ 1 = V 523 := pow_one _
  have p523_2 : (V 523) ^ 2 = V 101 := descent_word_chain ι hζ 101 p523_1 p523_1 (by decide +kernel)
  have p523_4 : (V 523) ^ 4 = V 3054 := descent_word_chain ι hζ 3054 p523_2 p523_2 (by decide +kernel)
  have p523_8 : (V 523) ^ 8 = V 2433 := descent_word_chain ι hζ 2433 p523_4 p523_4 (by decide +kernel)
  have p523_16 : (V 523) ^ 16 = V 523 := descent_word_chain ι hζ 523 p523_8 p523_8 (by decide +kernel)
  have hD : (V 3608+1)^671 + (V 3608)^671 = V 523 := by
    rw [hp,p3609_671,p3608_671]
    exact phi13_add_words ι ζ 3792 3291 523 (by decide +kernel)
  refine ⟨V 3608,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 3437 3608 885 (by decide +kernel)
    change V 3437 + V 3608 = V 885 at hz
    rw [← p3608_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 885 4077 1 (by decide +kernel)
    change V 885 * V 4077 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    exact p523_16

end

section

variable {K : Type*} [Field K]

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

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem phi13_pow_step (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11)
    (u a b c p q : ℕ) (hp : (phi13WordVal ι ζ u)^p=phi13WordVal ι ζ a)
    (hq : (phi13WordVal ι ζ u)^q=phi13WordVal ι ζ b)
    (hm : ∀ i : Fin 12, phi13Decode c i=phi13Mul (phi13Decode a) (phi13Decode b) i) :
    (phi13WordVal ι ζ u)^(p+q)=phi13WordVal ι ζ c := by
  rw [pow_add,hp,hq]
  exact phi13_mul_words ι ζ hζ a b c hm

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_209 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^209+x^209=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 260)^1=V 260 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 260 260 260 24 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_3 := phi13_pow_step ι ζ hζ 260 24 260 1951 2 1 p0_2 p0_1 (by decide +kernel)
  have p0_6 := phi13_pow_step ι ζ hζ 260 1951 1951 511 3 3 p0_3 p0_3 (by decide +kernel)
  have p0_12 := phi13_pow_step ι ζ hζ 260 511 511 2720 6 6 p0_6 p0_6 (by decide +kernel)
  have p0_13 := phi13_pow_step ι ζ hζ 260 2720 260 2772 12 1 p0_12 p0_1 (by decide +kernel)
  have p0_26 := phi13_pow_step ι ζ hζ 260 2772 2772 3277 13 13 p0_13 p0_13 (by decide +kernel)
  have p0_52 := phi13_pow_step ι ζ hζ 260 3277 3277 3372 26 26 p0_26 p0_26 (by decide +kernel)
  have p0_104 := phi13_pow_step ι ζ hζ 260 3372 3372 1752 52 52 p0_52 p0_52 (by decide +kernel)
  have p0_208 := phi13_pow_step ι ζ hζ 260 1752 1752 3613 104 104 p0_104 p0_104 (by decide +kernel)
  have p0_209 := phi13_pow_step ι ζ hζ 260 3613 260 1285 208 1 p0_208 p0_1 (by decide +kernel)
  have p1_1 : (V 261)^1=V 261 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 261 261 261 25 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_3 := phi13_pow_step ι ζ hζ 261 25 261 1666 2 1 p1_2 p1_1 (by decide +kernel)
  have p1_6 := phi13_pow_step ι ζ hζ 261 1666 1666 166 3 3 p1_3 p1_3 (by decide +kernel)
  have p1_12 := phi13_pow_step ι ζ hζ 261 166 166 1046 6 6 p1_6 p1_6 (by decide +kernel)
  have p1_13 := phi13_pow_step ι ζ hζ 261 1046 261 622 12 1 p1_12 p1_1 (by decide +kernel)
  have p1_26 := phi13_pow_step ι ζ hζ 261 622 622 2955 13 13 p1_13 p1_13 (by decide +kernel)
  have p1_52 := phi13_pow_step ι ζ hζ 261 2955 2955 623 26 26 p1_26 p1_26 (by decide +kernel)
  have p1_104 := phi13_pow_step ι ζ hζ 261 623 623 2954 52 52 p1_52 p1_52 (by decide +kernel)
  have p1_208 := phi13_pow_step ι ζ hζ 261 2954 2954 622 104 104 p1_104 p1_104 (by decide +kernel)
  have p1_209 := phi13_pow_step ι ζ hζ 261 622 261 1477 208 1 p1_208 p1_1 (by decide +kernel)
  have p2_1 : (V 2080)^1=V 2080 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 2080 2080 2080 1536 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_3 := phi13_pow_step ι ζ hζ 2080 1536 2080 390 2 1 p2_2 p2_1 (by decide +kernel)
  have p2_6 := phi13_pow_step ι ζ hζ 2080 390 390 30 3 3 p2_3 p2_3 (by decide +kernel)
  have p2_12 := phi13_pow_step ι ζ hζ 2080 30 30 340 6 6 p2_6 p2_6 (by decide +kernel)
  have p2_13 := phi13_pow_step ι ζ hζ 2080 340 2080 2772 12 1 p2_12 p2_1 (by decide +kernel)
  have p2_26 := phi13_pow_step ι ζ hζ 2080 2772 2772 3277 13 13 p2_13 p2_13 (by decide +kernel)
  have p2_52 := phi13_pow_step ι ζ hζ 2080 3277 3277 3372 26 26 p2_26 p2_26 (by decide +kernel)
  have p2_104 := phi13_pow_step ι ζ hζ 2080 3372 3372 1752 52 52 p2_52 p2_52 (by decide +kernel)
  have p2_208 := phi13_pow_step ι ζ hζ 2080 1752 1752 3613 104 104 p2_104 p2_104 (by decide +kernel)
  have p2_209 := phi13_pow_step ι ζ hζ 2080 3613 2080 2089 208 1 p2_208 p2_1 (by decide +kernel)
  have p3_1 : (V 2081)^1=V 2081 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 2081 2081 2081 1537 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_3 := phi13_pow_step ι ζ hζ 2081 1537 2081 4007 2 1 p3_2 p3_1 (by decide +kernel)
  have p3_6 := phi13_pow_step ι ζ hζ 2081 4007 4007 1727 3 3 p3_3 p3_3 (by decide +kernel)
  have p3_12 := phi13_pow_step ι ζ hζ 2081 1727 1727 1527 6 6 p3_6 p3_6 (by decide +kernel)
  have p3_13 := phi13_pow_step ι ζ hζ 2081 1527 2081 623 12 1 p3_12 p3_1 (by decide +kernel)
  have p3_26 := phi13_pow_step ι ζ hζ 2081 623 623 2954 13 13 p3_13 p3_13 (by decide +kernel)
  have p3_52 := phi13_pow_step ι ζ hζ 2081 2954 2954 622 26 26 p3_26 p3_26 (by decide +kernel)
  have p3_104 := phi13_pow_step ι ζ hζ 2081 622 622 2955 52 52 p3_52 p3_52 (by decide +kernel)
  have p3_208 := phi13_pow_step ι ζ hζ 2081 2955 2955 623 104 104 p3_104 p3_104 (by decide +kernel)
  have p3_209 := phi13_pow_step ι ζ hζ 2081 623 2081 2281 208 1 p3_208 p3_1 (by decide +kernel)
  have p4_1 : (V 3250)^1=V 3250 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 3250 3250 3250 1926 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_3 := phi13_pow_step ι ζ hζ 3250 1926 3250 3495 2 1 p4_2 p4_1 (by decide +kernel)
  have p4_6 := phi13_pow_step ι ζ hζ 3250 3495 3495 1695 3 3 p4_3 p4_3 (by decide +kernel)
  have p4_12 := phi13_pow_step ι ζ hζ 3250 1695 1695 503 6 6 p4_6 p4_6 (by decide +kernel)
  have p4_13 := phi13_pow_step ι ζ hζ 3250 503 3250 580 12 1 p4_12 p4_1 (by decide +kernel)
  have p4_26 := phi13_pow_step ι ζ hζ 3250 580 580 4047 13 13 p4_13 p4_13 (by decide +kernel)
  have p4_52 := phi13_pow_step ι ζ hζ 3250 4047 4047 3328 26 26 p4_26 p4_26 (by decide +kernel)
  have p4_104 := phi13_pow_step ι ζ hζ 3250 3328 3328 648 52 52 p4_52 p4_52 (by decide +kernel)
  have p4_208 := phi13_pow_step ι ζ hζ 3250 648 648 98 104 104 p4_104 p4_104 (by decide +kernel)
  have p4_209 := phi13_pow_step ι ζ hζ 3250 98 3250 945 208 1 p4_208 p4_1 (by decide +kernel)
  have p5_1 : (V 3251)^1=V 3251 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 3251 3251 3251 1927 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_3 := phi13_pow_step ι ζ hζ 3251 1927 3251 1682 2 1 p5_2 p5_1 (by decide +kernel)
  have p5_6 := phi13_pow_step ι ζ hζ 3251 1682 1682 422 3 3 p5_3 p5_3 (by decide +kernel)
  have p5_12 := phi13_pow_step ι ζ hζ 3251 422 422 1054 6 6 p5_6 p5_6 (by decide +kernel)
  have p5_13 := phi13_pow_step ι ζ hζ 3251 1054 3251 2192 12 1 p5_12 p5_1 (by decide +kernel)
  have p5_26 := phi13_pow_step ι ζ hζ 3251 2192 2192 770 13 13 p5_13 p5_13 (by decide +kernel)
  have p5_52 := phi13_pow_step ι ζ hζ 3251 770 770 44 26 26 p5_26 p5_26 (by decide +kernel)
  have p5_104 := phi13_pow_step ι ζ hζ 3251 44 44 1104 52 52 p5_52 p5_52 (by decide +kernel)
  have p5_208 := phi13_pow_step ι ζ hζ 3251 1104 1104 3711 104 104 p5_104 p5_104 (by decide +kernel)
  have p5_209 := phi13_pow_step ι ζ hζ 3251 3711 3251 881 208 1 p5_208 p5_1 (by decide +kernel)
  have a0 : V 260+1=V 261 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 260 1 261 (by decide +kernel)
  have d0 : (V 260+1)^209+(V 260)^209=V 192 := by
    rw [a0]
    change (phi13WordVal ι ζ 261)^209+(phi13WordVal ι ζ 260)^209=phi13WordVal ι ζ 192
    rw [p1_209,p0_209]
    exact phi13_add_words ι ζ 1477 1285 192 (by decide +kernel)
  have d1 : (V 261+1)^209+(V 261)^209=V 192 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 2080+1=V 2081 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 2080 1 2081 (by decide +kernel)
  have d2 : (V 2080+1)^209+(V 2080)^209=V 192 := by
    rw [a2]
    change (phi13WordVal ι ζ 2081)^209+(phi13WordVal ι ζ 2080)^209=phi13WordVal ι ζ 192
    rw [p3_209,p2_209]
    exact phi13_add_words ι ζ 2281 2089 192 (by decide +kernel)
  have d3 : (V 2081+1)^209+(V 2081)^209=V 192 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 3250+1=V 3251 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 3250 1 3251 (by decide +kernel)
  have d4 : (V 3250+1)^209+(V 3250)^209=V 192 := by
    rw [a4]
    change (phi13WordVal ι ζ 3251)^209+(phi13WordVal ι ζ 3250)^209=phi13WordVal ι ζ 192
    rw [p5_209,p4_209]
    exact phi13_add_words ι ζ 881 945 192 (by decide +kernel)
  have d5 : (V 3251+1)^209+(V 3251)^209=V 192 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 260,V 261,V 2080,V 2081,V 3250,V 3251]
  have hmem (i : Fin 6) : (f i+1)^209+(f i)^209=V 192 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 261 260 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 2080 260 2340 4092 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 2080 261 2341 3277 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 2081 260 2341 3277 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 2081 261 2340 4092 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 2081 2080 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 3250 260 3510 2728 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 3250 261 3511 2046 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 3250 2080 1170 7 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 3250 2081 1171 1364 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 3251 260 3511 2046 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 3251 261 3510 2728 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 3251 2080 1171 1364 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 3251 2081 1170 7 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 3251 3250 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 192,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_307 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^307+x^307=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 16)^1=V 16 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 16 16 16 256 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_4 := phi13_pow_step ι ζ hζ 16 256 256 8 2 2 p0_2 p0_2 (by decide +kernel)
  have p0_8 := phi13_pow_step ι ζ hζ 16 8 8 64 4 4 p0_4 p0_4 (by decide +kernel)
  have p0_9 := phi13_pow_step ι ζ hζ 16 64 16 1024 8 1 p0_8 p0_1 (by decide +kernel)
  have p0_18 := phi13_pow_step ι ζ hζ 16 1024 1024 128 9 9 p0_9 p0_9 (by decide +kernel)
  have p0_19 := phi13_pow_step ι ζ hζ 16 128 16 2048 18 1 p0_18 p0_1 (by decide +kernel)
  have p0_38 := phi13_pow_step ι ζ hζ 16 2048 2048 512 19 19 p0_19 p0_19 (by decide +kernel)
  have p0_76 := phi13_pow_step ι ζ hζ 16 512 512 32 38 38 p0_38 p0_38 (by decide +kernel)
  have p0_152 := phi13_pow_step ι ζ hζ 16 32 32 1024 76 76 p0_76 p0_76 (by decide +kernel)
  have p0_153 := phi13_pow_step ι ζ hζ 16 1024 16 2 152 1 p0_152 p0_1 (by decide +kernel)
  have p0_306 := phi13_pow_step ι ζ hζ 16 2 2 4 153 153 p0_153 p0_153 (by decide +kernel)
  have p0_307 := phi13_pow_step ι ζ hζ 16 4 16 64 306 1 p0_306 p0_1 (by decide +kernel)
  have p1_1 : (V 17)^1=V 17 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 17 17 17 257 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_4 := phi13_pow_step ι ζ hζ 17 257 257 9 2 2 p1_2 p1_2 (by decide +kernel)
  have p1_8 := phi13_pow_step ι ζ hζ 17 9 9 65 4 4 p1_4 p1_4 (by decide +kernel)
  have p1_9 := phi13_pow_step ι ζ hζ 17 65 17 1105 8 1 p1_8 p1_1 (by decide +kernel)
  have p1_18 := phi13_pow_step ι ζ hζ 17 1105 1105 3710 9 9 p1_9 p1_9 (by decide +kernel)
  have p1_19 := phi13_pow_step ι ζ hζ 17 3710 17 2457 18 1 p1_18 p1_1 (by decide +kernel)
  have p1_38 := phi13_pow_step ι ζ hζ 17 2457 2457 843 19 19 p1_19 p1_19 (by decide +kernel)
  have p1_76 := phi13_pow_step ι ζ hζ 17 843 843 3986 38 38 p1_38 p1_38 (by decide +kernel)
  have p1_152 := phi13_pow_step ι ζ hζ 17 3986 3986 942 76 76 p1_76 p1_76 (by decide +kernel)
  have p1_153 := phi13_pow_step ι ζ hζ 17 942 17 1712 152 1 p1_152 p1_1 (by decide +kernel)
  have p1_306 := phi13_pow_step ι ζ hζ 17 1712 1712 1442 153 153 p1_153 p1_153 (by decide +kernel)
  have p1_307 := phi13_pow_step ι ζ hζ 17 1442 17 127 306 1 p1_306 p1_1 (by decide +kernel)
  have p2_1 : (V 400)^1=V 400 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 400 400 400 266 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_4 := phi13_pow_step ι ζ hζ 400 266 266 76 2 2 p2_2 p2_2 (by decide +kernel)
  have p2_8 := phi13_pow_step ι ζ hζ 400 76 76 4015 4 4 p2_4 p2_4 (by decide +kernel)
  have p2_9 := phi13_pow_step ι ζ hζ 400 4015 400 564 8 1 p2_8 p2_1 (by decide +kernel)
  have p2_18 := phi13_pow_step ι ζ hζ 400 564 564 1328 9 9 p2_9 p2_9 (by decide +kernel)
  have p2_19 := phi13_pow_step ι ζ hζ 400 1328 400 1216 18 1 p2_18 p2_1 (by decide +kernel)
  have p2_38 := phi13_pow_step ι ζ hζ 400 1216 1216 3965 19 19 p2_19 p2_19 (by decide +kernel)
  have p2_76 := phi13_pow_step ι ζ hζ 400 3965 3965 2054 38 38 p2_38 p2_38 (by decide +kernel)
  have p2_152 := phi13_pow_step ι ζ hζ 400 2054 2054 532 76 76 p2_76 p2_76 (by decide +kernel)
  have p2_153 := phi13_pow_step ι ζ hζ 400 532 400 166 152 1 p2_152 p2_1 (by decide +kernel)
  have p2_306 := phi13_pow_step ι ζ hζ 400 166 166 1046 153 153 p2_153 p2_153 (by decide +kernel)
  have p2_307 := phi13_pow_step ι ζ hζ 400 1046 400 941 306 1 p2_306 p2_1 (by decide +kernel)
  have p3_1 : (V 401)^1=V 401 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 401 401 401 267 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_4 := phi13_pow_step ι ζ hζ 401 267 267 77 2 2 p3_2 p3_2 (by decide +kernel)
  have p3_8 := phi13_pow_step ι ζ hζ 401 77 77 4014 4 4 p3_4 p3_4 (by decide +kernel)
  have p3_9 := phi13_pow_step ι ζ hζ 401 4014 401 3082 8 1 p3_8 p3_1 (by decide +kernel)
  have p3_18 := phi13_pow_step ι ζ hζ 401 3082 3082 708 9 9 p3_9 p3_9 (by decide +kernel)
  have p3_19 := phi13_pow_step ι ζ hζ 401 708 401 2200 18 1 p3_18 p3_1 (by decide +kernel)
  have p3_38 := phi13_pow_step ι ζ hζ 401 2200 2200 834 19 19 p3_19 p3_19 (by decide +kernel)
  have p3_76 := phi13_pow_step ι ζ hζ 401 834 834 4051 38 38 p3_38 p3_38 (by decide +kernel)
  have p3_152 := phi13_pow_step ι ζ hζ 401 4051 4051 3152 76 76 p3_76 p3_76 (by decide +kernel)
  have p3_153 := phi13_pow_step ι ζ hζ 401 3152 401 3834 152 1 p3_152 p3_1 (by decide +kernel)
  have p3_306 := phi13_pow_step ι ζ hζ 401 3834 3834 2073 153 153 p3_153 p3_153 (by decide +kernel)
  have p3_307 := phi13_pow_step ι ζ hζ 401 2073 401 914 306 1 p3_306 p3_1 (by decide +kernel)
  have p4_1 : (V 3462)^1=V 3462 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 3462 3462 3462 670 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_4 := phi13_pow_step ι ζ hζ 3462 670 670 374 2 2 p4_2 p4_2 (by decide +kernel)
  have p4_8 := phi13_pow_step ι ζ hζ 3462 374 374 2787 4 4 p4_4 p4_4 (by decide +kernel)
  have p4_9 := phi13_pow_step ι ζ hζ 3462 2787 3462 1196 8 1 p4_8 p4_1 (by decide +kernel)
  have p4_18 := phi13_pow_step ι ζ hζ 3462 1196 1196 1234 9 9 p4_9 p4_9 (by decide +kernel)
  have p4_19 := phi13_pow_step ι ζ hζ 3462 1234 3462 1928 18 1 p4_18 p4_1 (by decide +kernel)
  have p4_38 := phi13_pow_step ι ζ hζ 3462 1928 1928 234 19 19 p4_19 p4_19 (by decide +kernel)
  have p4_76 := phi13_pow_step ι ζ hζ 3462 234 234 3001 38 38 p4_38 p4_38 (by decide +kernel)
  have p4_152 := phi13_pow_step ι ζ hζ 3462 3001 3001 1899 76 76 p4_76 p4_76 (by decide +kernel)
  have p4_153 := phi13_pow_step ι ζ hζ 3462 1899 3462 1812 152 1 p4_152 p4_1 (by decide +kernel)
  have p4_306 := phi13_pow_step ι ζ hζ 3462 1812 1812 440 153 153 p4_153 p4_153 (by decide +kernel)
  have p4_307 := phi13_pow_step ι ζ hζ 3462 440 3462 450 306 1 p4_306 p4_1 (by decide +kernel)
  have p5_1 : (V 3463)^1=V 3463 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 3463 3463 3463 671 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_4 := phi13_pow_step ι ζ hζ 3463 671 671 375 2 2 p5_2 p5_2 (by decide +kernel)
  have p5_8 := phi13_pow_step ι ζ hζ 3463 375 375 2786 4 4 p5_4 p5_4 (by decide +kernel)
  have p5_9 := phi13_pow_step ι ζ hζ 3463 2786 3463 968 8 1 p5_8 p5_1 (by decide +kernel)
  have p5_18 := phi13_pow_step ι ζ hζ 3463 968 968 3989 9 9 p5_9 p5_9 (by decide +kernel)
  have p5_19 := phi13_pow_step ι ζ hζ 3463 3989 3463 3903 18 1 p5_18 p5_1 (by decide +kernel)
  have p5_38 := phi13_pow_step ι ζ hζ 3463 3903 3903 2045 19 19 p5_19 p5_19 (by decide +kernel)
  have p5_76 := phi13_pow_step ι ζ hζ 3463 2045 2045 2564 38 38 p5_38 p5_38 (by decide +kernel)
  have p5_152 := phi13_pow_step ι ζ hζ 3463 2564 2564 560 76 76 p5_76 p5_76 (by decide +kernel)
  have p5_153 := phi13_pow_step ι ζ hζ 3463 560 3463 1603 152 1 p5_152 p5_1 (by decide +kernel)
  have p5_306 := phi13_pow_step ι ζ hζ 3463 1603 1603 3930 153 153 p5_153 p5_153 (by decide +kernel)
  have p5_307 := phi13_pow_step ι ζ hζ 3463 3930 3463 509 306 1 p5_306 p5_1 (by decide +kernel)
  have a0 : V 16+1=V 17 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 16 1 17 (by decide +kernel)
  have d0 : (V 16+1)^307+(V 16)^307=V 63 := by
    rw [a0]
    change (phi13WordVal ι ζ 17)^307+(phi13WordVal ι ζ 16)^307=phi13WordVal ι ζ 63
    rw [p1_307,p0_307]
    exact phi13_add_words ι ζ 127 64 63 (by decide +kernel)
  have d1 : (V 17+1)^307+(V 17)^307=V 63 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 400+1=V 401 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 400 1 401 (by decide +kernel)
  have d2 : (V 400+1)^307+(V 400)^307=V 63 := by
    rw [a2]
    change (phi13WordVal ι ζ 401)^307+(phi13WordVal ι ζ 400)^307=phi13WordVal ι ζ 63
    rw [p3_307,p2_307]
    exact phi13_add_words ι ζ 914 941 63 (by decide +kernel)
  have d3 : (V 401+1)^307+(V 401)^307=V 63 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 3462+1=V 3463 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 3462 1 3463 (by decide +kernel)
  have d4 : (V 3462+1)^307+(V 3462)^307=V 63 := by
    rw [a4]
    change (phi13WordVal ι ζ 3463)^307+(phi13WordVal ι ζ 3462)^307=phi13WordVal ι ζ 63
    rw [p5_307,p4_307]
    exact phi13_add_words ι ζ 509 450 63 (by decide +kernel)
  have d5 : (V 3463+1)^307+(V 3463)^307=V 63 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 16,V 17,V 400,V 401,V 3462,V 3463]
  have hmem (i : Fin 6) : (f i+1)^307+(f i)^307=V 63 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 17 16 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 400 16 384 2709 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 400 17 385 3363 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 401 16 385 3363 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 401 17 384 2709 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 401 400 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 3462 16 3478 3446 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 3462 17 3479 860 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 3462 400 3094 3384 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 3462 401 3095 3487 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 3463 16 3479 860 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 3463 17 3478 3446 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 3463 400 3095 3487 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 3463 401 3094 3384 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 3463 3462 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 63,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_341 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^341+x^341=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 4082)^1=V 4082 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 4082 4082 4082 2129 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_4 := phi13_pow_step ι ζ hζ 4082 2129 2129 3326 2 2 p0_2 p0_2 (by decide +kernel)
  have p0_5 := phi13_pow_step ι ζ hζ 4082 3326 4082 372 4 1 p0_4 p0_1 (by decide +kernel)
  have p0_10 := phi13_pow_step ι ζ hζ 4082 372 372 2791 5 5 p0_5 p0_5 (by decide +kernel)
  have p0_20 := phi13_pow_step ι ζ hζ 4082 2791 2791 2504 10 10 p0_10 p0_10 (by decide +kernel)
  have p0_21 := phi13_pow_step ι ζ hζ 4082 2504 4082 1103 20 1 p0_20 p0_1 (by decide +kernel)
  have p0_42 := phi13_pow_step ι ζ hζ 4082 1103 1103 3882 21 21 p0_21 p0_21 (by decide +kernel)
  have p0_84 := phi13_pow_step ι ζ hζ 4082 3882 3882 1772 42 42 p0_42 p0_42 (by decide +kernel)
  have p0_85 := phi13_pow_step ι ζ hζ 4082 1772 4082 2379 84 1 p0_84 p0_1 (by decide +kernel)
  have p0_170 := phi13_pow_step ι ζ hζ 4082 2379 2379 3506 85 85 p0_85 p0_85 (by decide +kernel)
  have p0_340 := phi13_pow_step ι ζ hζ 4082 3506 3506 1934 170 170 p0_170 p0_170 (by decide +kernel)
  have p0_341 := phi13_pow_step ι ζ hζ 4082 1934 4082 1536 340 1 p0_340 p0_1 (by decide +kernel)
  have p1_1 : (V 4083)^1=V 4083 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 4083 4083 4083 2128 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_4 := phi13_pow_step ι ζ hζ 4083 2128 2128 3327 2 2 p1_2 p1_2 (by decide +kernel)
  have p1_5 := phi13_pow_step ι ζ hζ 4083 3327 4083 633 4 1 p1_4 p1_1 (by decide +kernel)
  have p1_10 := phi13_pow_step ι ζ hζ 4083 633 633 2718 5 5 p1_5 p1_5 (by decide +kernel)
  have p1_20 := phi13_pow_step ι ζ hζ 4083 2718 2718 886 10 10 p1_10 p1_10 (by decide +kernel)
  have p1_21 := phi13_pow_step ι ζ hζ 4083 886 4083 2092 20 1 p1_20 p1_1 (by decide +kernel)
  have p1_42 := phi13_pow_step ι ζ hζ 4083 2092 2092 1616 21 21 p1_21 p1_21 (by decide +kernel)
  have p1_84 := phi13_pow_step ι ζ hζ 4083 1616 1616 3679 42 42 p1_42 p1_42 (by decide +kernel)
  have p1_85 := phi13_pow_step ι ζ hζ 4083 3679 4083 854 84 1 p1_84 p1_1 (by decide +kernel)
  have p1_170 := phi13_pow_step ι ζ hζ 4083 854 854 3779 85 85 p1_85 p1_85 (by decide +kernel)
  have p1_340 := phi13_pow_step ι ζ hζ 4083 3779 3779 3416 170 170 p1_170 p1_170 (by decide +kernel)
  have p1_341 := phi13_pow_step ι ζ hζ 4083 3416 4083 1777 340 1 p1_340 p1_1 (by decide +kernel)
  have p2_1 : (V 2926)^1=V 2926 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 2926 2926 2926 2435 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_4 := phi13_pow_step ι ζ hζ 2926 2435 2435 527 2 2 p2_2 p2_2 (by decide +kernel)
  have p2_5 := phi13_pow_step ι ζ hζ 2926 527 2926 2096 4 1 p2_4 p2_1 (by decide +kernel)
  have p2_10 := phi13_pow_step ι ζ hζ 2926 2096 2096 1792 5 5 p2_5 p2_5 (by decide +kernel)
  have p2_20 := phi13_pow_step ι ζ hζ 2926 1792 1792 168 10 10 p2_10 p2_10 (by decide +kernel)
  have p2_21 := phi13_pow_step ι ζ hζ 2926 168 2926 404 20 1 p2_20 p2_1 (by decide +kernel)
  have p2_42 := phi13_pow_step ι ζ hζ 2926 404 404 282 21 21 p2_21 p2_21 (by decide +kernel)
  have p2_84 := phi13_pow_step ι ζ hζ 2926 282 282 332 42 42 p2_42 p2_42 (by decide +kernel)
  have p2_85 := phi13_pow_step ι ζ hζ 2926 332 2926 774 84 1 p2_84 p2_1 (by decide +kernel)
  have p2_170 := phi13_pow_step ι ζ hζ 2926 774 774 60 85 85 p2_85 p2_85 (by decide +kernel)
  have p2_340 := phi13_pow_step ι ζ hζ 2926 60 60 1360 170 170 p2_170 p2_170 (by decide +kernel)
  have p2_341 := phi13_pow_step ι ζ hζ 2926 1360 2926 1466 340 1 p2_340 p2_1 (by decide +kernel)
  have p3_1 : (V 2927)^1=V 2927 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 2927 2927 2927 2434 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_4 := phi13_pow_step ι ζ hζ 2927 2434 2434 526 2 2 p3_2 p3_2 (by decide +kernel)
  have p3_5 := phi13_pow_step ι ζ hζ 2927 526 2927 336 4 1 p3_4 p3_1 (by decide +kernel)
  have p3_10 := phi13_pow_step ι ζ hζ 2927 336 336 3831 5 5 p3_5 p3_5 (by decide +kernel)
  have p3_20 := phi13_pow_step ι ζ hζ 2927 3831 3831 2120 10 10 p3_10 p3_10 (by decide +kernel)
  have p3_21 := phi13_pow_step ι ζ hζ 2927 2120 2927 1416 20 1 p3_20 p3_1 (by decide +kernel)
  have p3_42 := phi13_pow_step ι ζ hζ 2927 1416 1416 202 21 21 p3_21 p3_21 (by decide +kernel)
  have p3_84 := phi13_pow_step ι ζ hζ 2927 202 202 4025 42 42 p3_42 p3_42 (by decide +kernel)
  have p3_85 := phi13_pow_step ι ζ hζ 2927 4025 2927 2813 84 1 p3_84 p3_1 (by decide +kernel)
  have p3_170 := phi13_pow_step ι ζ hζ 2927 2813 2813 2188 85 85 p3_85 p3_85 (by decide +kernel)
  have p3_340 := phi13_pow_step ι ζ hζ 2927 2188 2188 594 170 170 p3_170 p3_170 (by decide +kernel)
  have p3_341 := phi13_pow_step ι ζ hζ 2927 594 2927 1355 340 1 p3_340 p3_1 (by decide +kernel)
  have p4_1 : (V 118)^1=V 118 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 118 118 118 2795 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_4 := phi13_pow_step ι ζ hζ 118 2795 2795 2456 2 2 p4_2 p4_2 (by decide +kernel)
  have p4_5 := phi13_pow_step ι ζ hζ 118 2456 118 1584 4 1 p4_4 p4_1 (by decide +kernel)
  have p4_10 := phi13_pow_step ι ζ hζ 118 1584 1584 1440 5 5 p4_5 p4_5 (by decide +kernel)
  have p4_20 := phi13_pow_step ι ζ hζ 118 1440 1440 1162 10 10 p4_10 p4_10 (by decide +kernel)
  have p4_21 := phi13_pow_step ι ζ hζ 118 1162 118 83 20 1 p4_20 p4_1 (by decide +kernel)
  have p4_42 := phi13_pow_step ι ζ hζ 118 83 83 3834 21 21 p4_21 p4_21 (by decide +kernel)
  have p4_84 := phi13_pow_step ι ζ hζ 118 3834 3834 2073 42 42 p4_42 p4_42 (by decide +kernel)
  have p4_85 := phi13_pow_step ι ζ hζ 118 2073 118 2884 84 1 p4_84 p4_1 (by decide +kernel)
  have p4_170 := phi13_pow_step ι ζ hζ 118 2884 2884 3527 85 85 p4_85 p4_85 (by decide +kernel)
  have p4_340 := phi13_pow_step ι ζ hζ 118 3527 3527 3424 170 170 p4_170 p4_170 (by decide +kernel)
  have p4_341 := phi13_pow_step ι ζ hζ 118 3424 118 3408 340 1 p4_340 p4_1 (by decide +kernel)
  have p5_1 : (V 119)^1=V 119 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 119 119 119 2794 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_4 := phi13_pow_step ι ζ hζ 119 2794 2794 2457 2 2 p5_2 p5_2 (by decide +kernel)
  have p5_5 := phi13_pow_step ι ζ hζ 119 2457 119 4063 4 1 p5_4 p5_1 (by decide +kernel)
  have p5_10 := phi13_pow_step ι ζ hζ 119 4063 4063 3072 5 5 p5_5 p5_5 (by decide +kernel)
  have p5_20 := phi13_pow_step ι ζ hζ 119 3072 3072 640 10 10 p5_10 p5_10 (by decide +kernel)
  have p5_21 := phi13_pow_step ι ζ hζ 119 640 119 2681 20 1 p5_20 p5_1 (by decide +kernel)
  have p5_42 := phi13_pow_step ι ζ hζ 119 2681 2681 2206 21 21 p5_21 p5_21 (by decide +kernel)
  have p5_84 := phi13_pow_step ι ζ hζ 119 2206 2206 854 42 42 p5_42 p5_42 (by decide +kernel)
  have p5_85 := phi13_pow_step ι ζ hζ 119 854 119 646 84 1 p5_84 p5_1 (by decide +kernel)
  have p5_170 := phi13_pow_step ι ζ hζ 119 646 646 54 85 85 p5_85 p5_85 (by decide +kernel)
  have p5_340 := phi13_pow_step ι ζ hζ 119 54 54 1300 170 170 p5_170 p5_170 (by decide +kernel)
  have p5_341 := phi13_pow_step ι ζ hζ 119 1300 119 3489 340 1 p5_340 p5_1 (by decide +kernel)
  have a0 : V 4082+1=V 4083 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 4082 1 4083 (by decide +kernel)
  have d0 : (V 4082+1)^341+(V 4082)^341=V 241 := by
    rw [a0]
    change (phi13WordVal ι ζ 4083)^341+(phi13WordVal ι ζ 4082)^341=phi13WordVal ι ζ 241
    rw [p1_341,p0_341]
    exact phi13_add_words ι ζ 1777 1536 241 (by decide +kernel)
  have d1 : (V 4083+1)^341+(V 4083)^341=V 241 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 2926+1=V 2927 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 2926 1 2927 (by decide +kernel)
  have d2 : (V 2926+1)^341+(V 2926)^341=V 241 := by
    rw [a2]
    change (phi13WordVal ι ζ 2927)^341+(phi13WordVal ι ζ 2926)^341=phi13WordVal ι ζ 241
    rw [p3_341,p2_341]
    exact phi13_add_words ι ζ 1355 1466 241 (by decide +kernel)
  have d3 : (V 2927+1)^341+(V 2927)^341=V 241 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 118+1=V 119 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 118 1 119 (by decide +kernel)
  have d4 : (V 118+1)^341+(V 118)^341=V 241 := by
    rw [a4]
    change (phi13WordVal ι ζ 119)^341+(phi13WordVal ι ζ 118)^341=phi13WordVal ι ζ 241
    rw [p5_341,p4_341]
    exact phi13_add_words ι ζ 3489 3408 241 (by decide +kernel)
  have d5 : (V 119+1)^341+(V 119)^341=V 241 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 4082,V 4083,V 2926,V 2927,V 118,V 119]
  have hmem (i : Fin 6) : (f i+1)^341+(f i)^341=V 241 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 4083 4082 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 2926 4082 1180 3047 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 2926 4083 1181 919 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 2927 4082 1181 919 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 2927 4083 1180 3047 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 2927 2926 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 118 4082 3972 2740 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 118 4083 3973 769 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 118 2926 2840 1807 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 118 2927 2841 577 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 119 4082 3973 769 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 119 4083 3972 2740 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 119 2926 2841 577 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 119 2927 2840 1807 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 119 118 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 241,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_461 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^461+x^461=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 772)^1=V 772 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 772 772 772 56 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_3 := phi13_pow_step ι ζ hζ 772 56 772 2274 2 1 p0_2 p0_1 (by decide +kernel)
  have p0_6 := phi13_pow_step ι ζ hζ 772 2274 2274 2553 3 3 p0_3 p0_3 (by decide +kernel)
  have p0_7 := phi13_pow_step ι ζ hζ 772 2553 772 3125 6 1 p0_6 p0_1 (by decide +kernel)
  have p0_14 := phi13_pow_step ι ζ hζ 772 3125 3125 1937 7 7 p0_7 p0_7 (by decide +kernel)
  have p0_28 := phi13_pow_step ι ζ hζ 772 1937 1937 427 14 14 p0_14 p0_14 (by decide +kernel)
  have p0_56 := phi13_pow_step ι ζ hζ 772 427 427 1103 28 28 p0_28 p0_28 (by decide +kernel)
  have p0_57 := phi13_pow_step ι ζ hζ 772 1103 772 90 56 1 p0_56 p0_1 (by decide +kernel)
  have p0_114 := phi13_pow_step ι ζ hζ 772 90 90 3771 57 57 p0_57 p0_57 (by decide +kernel)
  have p0_115 := phi13_pow_step ι ζ hζ 772 3771 772 2188 114 1 p0_114 p0_1 (by decide +kernel)
  have p0_230 := phi13_pow_step ι ζ hζ 772 2188 2188 594 115 115 p0_115 p0_115 (by decide +kernel)
  have p0_460 := phi13_pow_step ι ζ hζ 772 594 594 3803 230 230 p0_230 p0_230 (by decide +kernel)
  have p0_461 := phi13_pow_step ι ζ hζ 772 3803 772 2313 460 1 p0_460 p0_1 (by decide +kernel)
  have p1_1 : (V 773)^1=V 773 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 773 773 773 57 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_3 := phi13_pow_step ι ζ hζ 773 57 773 3039 2 1 p1_2 p1_1 (by decide +kernel)
  have p1_6 := phi13_pow_step ι ζ hζ 773 3039 3039 3200 3 3 p1_3 p1_3 (by decide +kernel)
  have p1_7 := phi13_pow_step ι ζ hζ 773 3200 773 466 6 1 p1_6 p1_1 (by decide +kernel)
  have p1_14 := phi13_pow_step ι ζ hζ 773 466 466 3825 7 7 p1_7 p1_7 (by decide +kernel)
  have p1_28 := phi13_pow_step ι ζ hζ 773 3825 3825 2140 14 14 p1_14 p1_14 (by decide +kernel)
  have p1_56 := phi13_pow_step ι ζ hζ 773 2140 2140 3247 28 28 p1_28 p1_28 (by decide +kernel)
  have p1_57 := phi13_pow_step ι ζ hζ 773 3247 773 4029 56 1 p1_56 p1_1 (by decide +kernel)
  have p1_114 := phi13_pow_step ι ζ hζ 773 4029 4029 2043 57 57 p1_57 p1_57 (by decide +kernel)
  have p1_115 := phi13_pow_step ι ζ hζ 773 2043 773 2728 114 1 p1_114 p1_1 (by decide +kernel)
  have p1_230 := phi13_pow_step ι ζ hζ 773 2728 2728 1634 115 115 p1_115 p1_115 (by decide +kernel)
  have p1_460 := phi13_pow_step ι ζ hζ 773 1634 1634 2907 230 230 p1_230 p1_230 (by decide +kernel)
  have p1_461 := phi13_pow_step ι ζ hζ 773 2907 773 3033 460 1 p1_460 p1_1 (by decide +kernel)
  have p2_1 : (V 1090)^1=V 1090 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 1090 1090 1090 3963 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_3 := phi13_pow_step ι ζ hζ 1090 3963 1090 3527 2 1 p2_2 p2_1 (by decide +kernel)
  have p2_6 := phi13_pow_step ι ζ hζ 1090 3527 3527 3424 3 3 p2_3 p2_3 (by decide +kernel)
  have p2_7 := phi13_pow_step ι ζ hζ 1090 3424 1090 886 6 1 p2_6 p2_1 (by decide +kernel)
  have p2_14 := phi13_pow_step ι ζ hζ 1090 886 886 2755 7 7 p2_7 p2_7 (by decide +kernel)
  have p2_28 := phi13_pow_step ι ζ hζ 1090 2755 2755 3544 14 14 p2_14 p2_14 (by decide +kernel)
  have p2_56 := phi13_pow_step ι ζ hζ 1090 3544 3544 3125 28 28 p2_28 p2_28 (by decide +kernel)
  have p2_57 := phi13_pow_step ι ζ hζ 1090 3125 1090 180 56 1 p2_56 p2_1 (by decide +kernel)
  have p2_114 := phi13_pow_step ι ζ hζ 1090 180 180 1298 57 57 p2_57 p2_57 (by decide +kernel)
  have p2_115 := phi13_pow_step ι ζ hζ 1090 1298 1090 1548 114 1 p2_114 p2_1 (by decide +kernel)
  have p2_230 := phi13_pow_step ι ζ hζ 1090 1548 1548 240 115 115 p2_115 p2_115 (by decide +kernel)
  have p2_460 := phi13_pow_step ι ζ hζ 1090 240 240 2813 230 230 p2_230 p2_230 (by decide +kernel)
  have p2_461 := phi13_pow_step ι ζ hζ 1090 2813 1090 15 460 1 p2_460 p2_1 (by decide +kernel)
  have p3_1 : (V 1091)^1=V 1091 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 1091 1091 1091 3962 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_3 := phi13_pow_step ι ζ hζ 1091 3962 1091 1791 2 1 p3_2 p3_1 (by decide +kernel)
  have p3_6 := phi13_pow_step ι ζ hζ 1091 1791 1791 2568 3 3 p3_3 p3_3 (by decide +kernel)
  have p3_7 := phi13_pow_step ι ζ hζ 1091 2568 1091 690 6 1 p3_6 p3_1 (by decide +kernel)
  have p3_14 := phi13_pow_step ι ζ hζ 1091 690 690 1318 7 7 p3_7 p3_7 (by decide +kernel)
  have p3_28 := phi13_pow_step ι ζ hζ 1091 1318 1318 1180 14 14 p3_14 p3_14 (by decide +kernel)
  have p3_56 := phi13_pow_step ι ζ hζ 1091 1180 1180 466 28 28 p3_28 p3_28 (by decide +kernel)
  have p3_57 := phi13_pow_step ι ζ hζ 1091 466 1091 304 56 1 p3_56 p3_1 (by decide +kernel)
  have p3_114 := phi13_pow_step ι ζ hζ 1091 304 304 1288 57 57 p3_57 p3_57 (by decide +kernel)
  have p3_115 := phi13_pow_step ι ζ hζ 1091 1288 1091 3507 114 1 p3_114 p3_1 (by decide +kernel)
  have p3_230 := phi13_pow_step ι ζ hζ 1091 3507 3507 1935 115 115 p3_115 p3_115 (by decide +kernel)
  have p3_460 := phi13_pow_step ι ζ hζ 1091 1935 1935 255 230 230 p3_230 p3_230 (by decide +kernel)
  have p3_461 := phi13_pow_step ι ζ hζ 1091 255 1091 735 460 1 p3_460 p3_1 (by decide +kernel)
  have p4_1 : (V 2096)^1=V 2096 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 2096 2096 2096 1792 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_3 := phi13_pow_step ι ζ hζ 2096 1792 2096 3643 2 1 p4_2 p4_1 (by decide +kernel)
  have p4_6 := phi13_pow_step ι ζ hζ 2096 3643 3643 2021 3 3 p4_3 p4_3 (by decide +kernel)
  have p4_7 := phi13_pow_step ι ζ hζ 2096 2021 2096 2829 6 1 p4_6 p4_1 (by decide +kernel)
  have p4_14 := phi13_pow_step ι ζ hζ 2096 2829 2829 633 7 7 p4_7 p4_7 (by decide +kernel)
  have p4_28 := phi13_pow_step ι ζ hζ 2096 633 633 2718 14 14 p4_14 p4_14 (by decide +kernel)
  have p4_56 := phi13_pow_step ι ζ hζ 2096 2718 2718 886 28 28 p4_28 p4_28 (by decide +kernel)
  have p4_57 := phi13_pow_step ι ζ hζ 2096 886 2096 2431 56 1 p4_56 p4_1 (by decide +kernel)
  have p4_114 := phi13_pow_step ι ζ hζ 2096 2431 2431 2210 57 57 p4_57 p4_57 (by decide +kernel)
  have p4_115 := phi13_pow_step ι ζ hζ 2096 2210 2096 3140 114 1 p4_114 p4_1 (by decide +kernel)
  have p4_230 := phi13_pow_step ι ζ hζ 2096 3140 3140 3439 115 115 p4_115 p4_115 (by decide +kernel)
  have p4_460 := phi13_pow_step ι ζ hζ 2096 3439 3439 2338 230 230 p4_230 p4_230 (by decide +kernel)
  have p4_461 := phi13_pow_step ι ζ hζ 2096 2338 2096 1061 460 1 p4_460 p4_1 (by decide +kernel)
  have p5_1 : (V 2097)^1=V 2097 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 2097 2097 2097 1793 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_3 := phi13_pow_step ι ζ hζ 2097 1793 2097 266 2 1 p5_2 p5_1 (by decide +kernel)
  have p5_6 := phi13_pow_step ι ζ hζ 2097 266 266 76 3 3 p5_3 p5_3 (by decide +kernel)
  have p5_7 := phi13_pow_step ι ζ hζ 2097 76 2097 3359 6 1 p5_6 p5_1 (by decide +kernel)
  have p5_14 := phi13_pow_step ι ζ hζ 2097 3359 3359 989 7 7 p5_7 p5_7 (by decide +kernel)
  have p5_28 := phi13_pow_step ι ζ hζ 2097 989 989 3716 14 14 p5_14 p5_14 (by decide +kernel)
  have p5_56 := phi13_pow_step ι ζ hζ 2097 3716 3716 690 28 28 p5_28 p5_28 (by decide +kernel)
  have p5_57 := phi13_pow_step ι ζ hζ 2097 690 2097 3965 56 1 p5_56 p5_1 (by decide +kernel)
  have p5_114 := phi13_pow_step ι ζ hζ 2097 3965 3965 2054 57 57 p5_57 p5_57 (by decide +kernel)
  have p5_115 := phi13_pow_step ι ζ hζ 2097 2054 2097 1364 114 1 p5_114 p5_1 (by decide +kernel)
  have p5_230 := phi13_pow_step ι ζ hζ 2097 1364 1364 3687 115 115 p5_115 p5_115 (by decide +kernel)
  have p5_460 := phi13_pow_step ι ζ hζ 2097 3687 3687 2378 230 230 p5_230 p5_230 (by decide +kernel)
  have p5_461 := phi13_pow_step ι ζ hζ 2097 2378 2097 1781 460 1 p5_460 p5_1 (by decide +kernel)
  have a0 : V 772+1=V 773 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 772 1 773 (by decide +kernel)
  have d0 : (V 772+1)^461+(V 772)^461=V 720 := by
    rw [a0]
    change (phi13WordVal ι ζ 773)^461+(phi13WordVal ι ζ 772)^461=phi13WordVal ι ζ 720
    rw [p1_461,p0_461]
    exact phi13_add_words ι ζ 3033 2313 720 (by decide +kernel)
  have d1 : (V 773+1)^461+(V 773)^461=V 720 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 1090+1=V 1091 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 1090 1 1091 (by decide +kernel)
  have d2 : (V 1090+1)^461+(V 1090)^461=V 720 := by
    rw [a2]
    change (phi13WordVal ι ζ 1091)^461+(phi13WordVal ι ζ 1090)^461=phi13WordVal ι ζ 720
    rw [p3_461,p2_461]
    exact phi13_add_words ι ζ 735 15 720 (by decide +kernel)
  have d3 : (V 1091+1)^461+(V 1091)^461=V 720 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 2096+1=V 2097 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 2096 1 2097 (by decide +kernel)
  have d4 : (V 2096+1)^461+(V 2096)^461=V 720 := by
    rw [a4]
    change (phi13WordVal ι ζ 2097)^461+(phi13WordVal ι ζ 2096)^461=phi13WordVal ι ζ 720
    rw [p5_461,p4_461]
    exact phi13_add_words ι ζ 1781 1061 720 (by decide +kernel)
  have d5 : (V 2097+1)^461+(V 2097)^461=V 720 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 772,V 773,V 1090,V 1091,V 2096,V 2097]
  have hmem (i : Fin 6) : (f i+1)^461+(f i)^461=V 720 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 773 772 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 1090 772 1862 809 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 1090 773 1863 1329 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 1091 772 1863 1329 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 1091 773 1862 809 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 1091 1090 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 2096 772 2868 1224 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 2096 773 2869 2580 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 2096 1090 3186 4024 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 2096 1091 3187 1916 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 2097 772 2869 2580 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 2097 773 2868 1224 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 2097 1090 3187 1916 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 2097 1091 3186 4024 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 2097 2096 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 720,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_479 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^479+x^479=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 130)^1=V 130 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 130 130 130 6 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_3 := phi13_pow_step ι ζ hζ 130 6 130 780 2 1 p0_2 p0_1 (by decide +kernel)
  have p0_6 := phi13_pow_step ι ζ hζ 130 780 780 120 3 3 p0_3 p0_3 (by decide +kernel)
  have p0_7 := phi13_pow_step ι ζ hζ 130 120 130 782 6 1 p0_6 p0_1 (by decide +kernel)
  have p0_14 := phi13_pow_step ι ζ hζ 130 782 782 124 7 7 p0_7 p0_7 (by decide +kernel)
  have p0_28 := phi13_pow_step ι ζ hζ 130 124 124 2735 14 14 p0_14 p0_14 (by decide +kernel)
  have p0_29 := phi13_pow_step ι ζ hζ 130 2735 130 756 28 1 p0_28 p0_1 (by decide +kernel)
  have p0_58 := phi13_pow_step ι ζ hζ 130 756 756 2765 29 29 p0_29 p0_29 (by decide +kernel)
  have p0_59 := phi13_pow_step ι ζ hζ 130 2765 130 3278 58 1 p0_58 p0_1 (by decide +kernel)
  have p0_118 := phi13_pow_step ι ζ hζ 130 3278 3278 3369 59 59 p0_59 p0_59 (by decide +kernel)
  have p0_119 := phi13_pow_step ι ζ hζ 130 3369 130 3814 118 1 p0_118 p0_1 (by decide +kernel)
  have p0_238 := phi13_pow_step ι ζ hζ 130 3814 3814 2377 119 119 p0_119 p0_119 (by decide +kernel)
  have p0_239 := phi13_pow_step ι ζ hζ 130 2377 130 2504 238 1 p0_238 p0_1 (by decide +kernel)
  have p0_478 := phi13_pow_step ι ζ hζ 130 2504 2504 3509 239 239 p0_239 p0_239 (by decide +kernel)
  have p0_479 := phi13_pow_step ι ζ hζ 130 3509 130 476 478 1 p0_478 p0_1 (by decide +kernel)
  have p1_1 : (V 131)^1=V 131 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 131 131 131 7 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_3 := phi13_pow_step ι ζ hζ 131 7 131 905 2 1 p1_2 p1_1 (by decide +kernel)
  have p1_6 := phi13_pow_step ι ζ hζ 131 905 905 107 3 3 p1_3 p1_3 (by decide +kernel)
  have p1_7 := phi13_pow_step ι ζ hζ 131 107 131 2755 6 1 p1_6 p1_1 (by decide +kernel)
  have p1_14 := phi13_pow_step ι ζ hζ 131 2755 2755 3544 7 7 p1_7 p1_7 (by decide +kernel)
  have p1_28 := phi13_pow_step ι ζ hζ 131 3544 3544 3125 14 14 p1_14 p1_14 (by decide +kernel)
  have p1_29 := phi13_pow_step ι ζ hζ 131 3125 131 3823 28 1 p1_28 p1_1 (by decide +kernel)
  have p1_58 := phi13_pow_step ι ζ hζ 131 3823 3823 2312 29 29 p1_29 p1_29 (by decide +kernel)
  have p1_59 := phi13_pow_step ι ζ hζ 131 2312 131 195 58 1 p1_58 p1_1 (by decide +kernel)
  have p1_118 := phi13_pow_step ι ζ hζ 131 195 195 4088 59 59 p1_59 p1_59 (by decide +kernel)
  have p1_119 := phi13_pow_step ι ζ hζ 131 4088 131 3127 118 1 p1_118 p1_1 (by decide +kernel)
  have p1_238 := phi13_pow_step ι ζ hζ 131 3127 3127 1941 119 119 p1_119 p1_119 (by decide +kernel)
  have p1_239 := phi13_pow_step ι ζ hζ 131 1941 131 545 238 1 p1_238 p1_1 (by decide +kernel)
  have p1_478 := phi13_pow_step ι ζ hζ 131 545 545 1057 239 239 p1_239 p1_239 (by decide +kernel)
  have p1_479 := phi13_pow_step ι ζ hζ 131 1057 131 780 478 1 p1_478 p1_1 (by decide +kernel)
  have p2_1 : (V 272)^1=V 272 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 272 272 272 264 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_3 := phi13_pow_step ι ζ hζ 272 264 272 1911 2 1 p2_2 p2_1 (by decide +kernel)
  have p2_6 := phi13_pow_step ι ζ hζ 272 1911 1911 2626 3 3 p2_3 p2_3 (by decide +kernel)
  have p2_7 := phi13_pow_step ι ζ hζ 272 2626 272 1655 6 1 p2_6 p2_1 (by decide +kernel)
  have p2_14 := phi13_pow_step ι ζ hζ 272 1655 1655 2634 7 7 p2_7 p2_7 (by decide +kernel)
  have p2_28 := phi13_pow_step ι ζ hζ 272 2634 2634 3483 14 14 p2_14 p2_14 (by decide +kernel)
  have p2_29 := phi13_pow_step ι ζ hζ 272 3483 272 730 28 1 p2_28 p2_1 (by decide +kernel)
  have p2_58 := phi13_pow_step ι ζ hζ 272 730 730 3737 29 29 p2_29 p2_29 (by decide +kernel)
  have p2_59 := phi13_pow_step ι ζ hζ 272 3737 272 3868 58 1 p2_58 p2_1 (by decide +kernel)
  have p2_118 := phi13_pow_step ι ζ hζ 272 3868 3868 1016 59 59 p2_59 p2_59 (by decide +kernel)
  have p2_119 := phi13_pow_step ι ζ hζ 272 1016 272 1950 118 1 p2_118 p2_1 (by decide +kernel)
  have p2_238 := phi13_pow_step ι ζ hζ 272 1950 1950 510 119 119 p2_119 p2_119 (by decide +kernel)
  have p2_239 := phi13_pow_step ι ζ hζ 272 510 272 495 238 1 p2_238 p2_1 (by decide +kernel)
  have p2_478 := phi13_pow_step ι ζ hζ 272 495 495 2976 239 239 p2_239 p2_239 (by decide +kernel)
  have p2_479 := phi13_pow_step ι ζ hζ 272 2976 272 1447 478 1 p2_478 p2_1 (by decide +kernel)
  have p3_1 : (V 273)^1=V 273 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 273 273 273 265 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_3 := phi13_pow_step ι ζ hζ 273 265 273 1902 2 1 p3_2 p3_1 (by decide +kernel)
  have p3_6 := phi13_pow_step ι ζ hζ 273 1902 1902 2819 3 3 p3_3 p3_3 (by decide +kernel)
  have p3_7 := phi13_pow_step ι ζ hζ 273 2819 273 1937 6 1 p3_6 p3_1 (by decide +kernel)
  have p3_14 := phi13_pow_step ι ζ hζ 273 1937 1937 427 7 7 p3_7 p3_7 (by decide +kernel)
  have p3_28 := phi13_pow_step ι ζ hζ 273 427 427 1103 14 14 p3_14 p3_14 (by decide +kernel)
  have p3_29 := phi13_pow_step ι ζ hζ 273 1103 273 3999 28 1 p3_28 p3_1 (by decide +kernel)
  have p3_58 := phi13_pow_step ι ζ hζ 273 3999 3999 1023 29 29 p3_29 p3_29 (by decide +kernel)
  have p3_59 := phi13_pow_step ι ζ hζ 273 1023 273 785 58 1 p3_58 p3_1 (by decide +kernel)
  have p3_118 := phi13_pow_step ι ζ hζ 273 785 785 297 59 59 p3_59 p3_59 (by decide +kernel)
  have p3_119 := phi13_pow_step ι ζ hζ 273 297 273 1359 118 1 p3_118 p3_1 (by decide +kernel)
  have p3_238 := phi13_pow_step ι ζ hζ 273 1359 1359 3874 119 119 p3_119 p3_119 (by decide +kernel)
  have p3_239 := phi13_pow_step ι ζ hζ 273 3874 273 131 238 1 p3_238 p3_1 (by decide +kernel)
  have p3_478 := phi13_pow_step ι ζ hζ 273 131 131 7 239 239 p3_239 p3_239 (by decide +kernel)
  have p3_479 := phi13_pow_step ι ζ hζ 273 7 273 1911 478 1 p3_478 p3_1 (by decide +kernel)
  have p4_1 : (V 544)^1=V 544 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 544 544 544 1056 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_3 := phi13_pow_step ι ζ hζ 544 1056 544 1094 2 1 p4_2 p4_1 (by decide +kernel)
  have p4_6 := phi13_pow_step ι ζ hζ 544 1094 1094 3947 3 3 p4_3 p4_3 (by decide +kernel)
  have p4_7 := phi13_pow_step ι ζ hζ 544 3947 544 1126 6 1 p4_6 p4_1 (by decide +kernel)
  have p4_14 := phi13_pow_step ι ζ hζ 544 1126 1126 2923 7 7 p4_7 p4_7 (by decide +kernel)
  have p4_28 := phi13_pow_step ι ζ hζ 544 2923 2923 2450 14 14 p4_14 p4_14 (by decide +kernel)
  have p4_29 := phi13_pow_step ι ζ hζ 544 2450 544 2351 28 1 p4_28 p4_1 (by decide +kernel)
  have p4_58 := phi13_pow_step ι ζ hζ 544 2351 2351 1629 29 29 p4_29 p4_29 (by decide +kernel)
  have p4_59 := phi13_pow_step ι ζ hζ 544 1629 544 3644 58 1 p4_58 p4_1 (by decide +kernel)
  have p4_118 := phi13_pow_step ι ζ hζ 544 3644 3644 2032 59 59 p4_59 p4_59 (by decide +kernel)
  have p4_119 := phi13_pow_step ι ζ hζ 544 2032 544 391 118 1 p4_118 p4_1 (by decide +kernel)
  have p4_238 := phi13_pow_step ι ζ hζ 544 391 391 31 119 119 p4_119 p4_119 (by decide +kernel)
  have p4_239 := phi13_pow_step ι ζ hζ 544 31 544 542 238 1 p4_238 p4_1 (by decide +kernel)
  have p4_478 := phi13_pow_step ι ζ hζ 544 542 542 372 239 239 p4_239 p4_239 (by decide +kernel)
  have p4_479 := phi13_pow_step ι ζ hζ 544 372 544 1686 478 1 p4_478 p4_1 (by decide +kernel)
  have p5_1 : (V 545)^1=V 545 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 545 545 545 1057 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_3 := phi13_pow_step ι ζ hζ 545 1057 545 583 2 1 p5_2 p5_1 (by decide +kernel)
  have p5_6 := phi13_pow_step ι ζ hζ 545 583 583 4042 3 3 p5_3 p5_3 (by decide +kernel)
  have p5_7 := phi13_pow_step ι ζ hζ 545 4042 545 633 6 1 p5_6 p5_1 (by decide +kernel)
  have p5_14 := phi13_pow_step ι ζ hζ 545 633 633 2718 7 7 p5_7 p5_7 (by decide +kernel)
  have p5_28 := phi13_pow_step ι ζ hζ 545 2718 2718 886 14 14 p5_14 p5_14 (by decide +kernel)
  have p5_29 := phi13_pow_step ι ζ hζ 545 886 545 386 28 1 p5_28 p5_1 (by decide +kernel)
  have p5_58 := phi13_pow_step ι ζ hζ 545 386 386 14 29 29 p5_29 p5_29 (by decide +kernel)
  have p5_59 := phi13_pow_step ι ζ hζ 545 14 545 561 58 1 p5_58 p5_1 (by decide +kernel)
  have p5_118 := phi13_pow_step ι ζ hζ 545 561 561 1313 59 59 p5_59 p5_59 (by decide +kernel)
  have p5_119 := phi13_pow_step ι ζ hζ 545 1313 545 854 118 1 p5_118 p5_1 (by decide +kernel)
  have p5_238 := phi13_pow_step ι ζ hζ 545 854 854 3779 119 119 p5_119 p5_119 (by decide +kernel)
  have p5_239 := phi13_pow_step ι ζ hζ 545 3779 545 4030 238 1 p5_238 p5_1 (by decide +kernel)
  have p5_478 := phi13_pow_step ι ζ hζ 545 4030 4030 2046 239 239 p5_239 p5_239 (by decide +kernel)
  have p5_479 := phi13_pow_step ι ζ hζ 545 2046 545 1094 478 1 p5_478 p5_1 (by decide +kernel)
  have a0 : V 130+1=V 131 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 130 1 131 (by decide +kernel)
  have d0 : (V 130+1)^479+(V 130)^479=V 720 := by
    rw [a0]
    change (phi13WordVal ι ζ 131)^479+(phi13WordVal ι ζ 130)^479=phi13WordVal ι ζ 720
    rw [p1_479,p0_479]
    exact phi13_add_words ι ζ 780 476 720 (by decide +kernel)
  have d1 : (V 131+1)^479+(V 131)^479=V 720 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 272+1=V 273 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 272 1 273 (by decide +kernel)
  have d2 : (V 272+1)^479+(V 272)^479=V 720 := by
    rw [a2]
    change (phi13WordVal ι ζ 273)^479+(phi13WordVal ι ζ 272)^479=phi13WordVal ι ζ 720
    rw [p3_479,p2_479]
    exact phi13_add_words ι ζ 1911 1447 720 (by decide +kernel)
  have d3 : (V 273+1)^479+(V 273)^479=V 720 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 544+1=V 545 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 544 1 545 (by decide +kernel)
  have d4 : (V 544+1)^479+(V 544)^479=V 720 := by
    rw [a4]
    change (phi13WordVal ι ζ 545)^479+(phi13WordVal ι ζ 544)^479=phi13WordVal ι ζ 720
    rw [p5_479,p4_479]
    exact phi13_add_words ι ζ 1094 1686 720 (by decide +kernel)
  have d5 : (V 545+1)^479+(V 545)^479=V 720 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 130,V 131,V 272,V 273,V 544,V 545]
  have hmem (i : Fin 6) : (f i+1)^479+(f i)^479=V 720 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 131 130 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 272 130 402 1522 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 272 131 403 1837 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 273 130 403 1837 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 273 131 402 1522 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 273 272 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 544 130 674 1357 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 544 131 675 952 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 544 272 816 1849 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 544 273 817 3900 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 545 130 675 952 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 545 131 674 1357 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 545 272 817 3900 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 545 273 816 1849 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 545 544 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 720,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_59 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^59+x^59=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 6)^1=V 6 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 6 6 6 20 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_3 := phi13_pow_step ι ζ hζ 6 20 6 120 2 1 p0_2 p0_1 (by decide +kernel)
  have p0_6 := phi13_pow_step ι ζ hζ 6 120 120 2751 3 3 p0_3 p0_3 (by decide +kernel)
  have p0_7 := phi13_pow_step ι ζ hζ 6 2751 6 124 6 1 p0_6 p0_1 (by decide +kernel)
  have p0_14 := phi13_pow_step ι ζ hζ 6 124 124 2735 7 7 p0_7 p0_7 (by decide +kernel)
  have p0_28 := phi13_pow_step ι ζ hζ 6 2735 2735 1655 14 14 p0_14 p0_14 (by decide +kernel)
  have p0_29 := phi13_pow_step ι ζ hζ 6 1655 6 2765 28 1 p0_28 p0_1 (by decide +kernel)
  have p0_58 := phi13_pow_step ι ζ hζ 6 2765 2765 3468 29 29 p0_29 p0_29 (by decide +kernel)
  have p0_59 := phi13_pow_step ι ζ hζ 6 3468 6 3369 58 1 p0_58 p0_1 (by decide +kernel)
  have p1_1 : (V 7)^1=V 7 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 7 7 7 21 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_3 := phi13_pow_step ι ζ hζ 7 21 7 107 2 1 p1_2 p1_1 (by decide +kernel)
  have p1_6 := phi13_pow_step ι ζ hζ 7 107 107 3002 3 3 p1_3 p1_3 (by decide +kernel)
  have p1_7 := phi13_pow_step ι ζ hζ 7 3002 7 3544 6 1 p1_6 p1_1 (by decide +kernel)
  have p1_14 := phi13_pow_step ι ζ hζ 7 3544 3544 3125 7 7 p1_7 p1_7 (by decide +kernel)
  have p1_28 := phi13_pow_step ι ζ hζ 7 3125 3125 1937 14 14 p1_14 p1_14 (by decide +kernel)
  have p1_29 := phi13_pow_step ι ζ hζ 7 1937 7 2312 28 1 p1_28 p1_1 (by decide +kernel)
  have p1_58 := phi13_pow_step ι ζ hζ 7 2312 2312 584 29 29 p1_29 p1_29 (by decide +kernel)
  have p1_59 := phi13_pow_step ι ζ hζ 7 584 7 4088 58 1 p1_58 p1_1 (by decide +kernel)
  have p2_1 : (V 264)^1=V 264 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 264 264 264 72 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_3 := phi13_pow_step ι ζ hζ 264 72 264 2626 2 1 p2_2 p2_1 (by decide +kernel)
  have p2_6 := phi13_pow_step ι ζ hζ 264 2626 2626 3547 3 3 p2_3 p2_3 (by decide +kernel)
  have p2_7 := phi13_pow_step ι ζ hζ 264 3547 264 2634 6 1 p2_6 p2_1 (by decide +kernel)
  have p2_14 := phi13_pow_step ι ζ hζ 264 2634 2634 3483 7 7 p2_7 p2_7 (by decide +kernel)
  have p2_28 := phi13_pow_step ι ζ hζ 264 3483 3483 975 14 14 p2_14 p2_14 (by decide +kernel)
  have p2_29 := phi13_pow_step ι ζ hζ 264 975 264 3737 28 1 p2_28 p2_1 (by decide +kernel)
  have p2_58 := phi13_pow_step ι ζ hζ 264 3737 3737 995 29 29 p2_29 p2_29 (by decide +kernel)
  have p2_59 := phi13_pow_step ι ζ hζ 264 995 264 1016 58 1 p2_58 p2_1 (by decide +kernel)
  have p3_1 : (V 265)^1=V 265 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 265 265 265 73 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_3 := phi13_pow_step ι ζ hζ 265 73 265 2819 2 1 p3_2 p3_1 (by decide +kernel)
  have p3_6 := phi13_pow_step ι ζ hζ 265 2819 2819 557 3 3 p3_3 p3_3 (by decide +kernel)
  have p3_7 := phi13_pow_step ι ζ hζ 265 557 265 427 6 1 p3_6 p3_1 (by decide +kernel)
  have p3_14 := phi13_pow_step ι ζ hζ 265 427 427 1103 7 7 p3_7 p3_7 (by decide +kernel)
  have p3_28 := phi13_pow_step ι ζ hζ 265 1103 1103 3882 14 14 p3_14 p3_14 (by decide +kernel)
  have p3_29 := phi13_pow_step ι ζ hζ 265 3882 265 1023 28 1 p3_28 p3_1 (by decide +kernel)
  have p3_58 := phi13_pow_step ι ζ hζ 265 1023 1023 2688 29 29 p3_29 p3_29 (by decide +kernel)
  have p3_59 := phi13_pow_step ι ζ hζ 265 2688 265 297 58 1 p3_58 p3_1 (by decide +kernel)
  have p4_1 : (V 1056)^1=V 1056 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 1056 1056 1056 1152 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_3 := phi13_pow_step ι ζ hζ 1056 1152 1056 3947 2 1 p4_2 p4_1 (by decide +kernel)
  have p4_6 := phi13_pow_step ι ζ hζ 1056 3947 3947 2322 3 3 p4_3 p4_3 (by decide +kernel)
  have p4_7 := phi13_pow_step ι ζ hζ 1056 2322 1056 2923 6 1 p4_6 p4_1 (by decide +kernel)
  have p4_14 := phi13_pow_step ι ζ hζ 1056 2923 2923 2450 7 7 p4_7 p4_7 (by decide +kernel)
  have p4_28 := phi13_pow_step ι ζ hζ 1056 2450 2450 782 14 14 p4_14 p4_14 (by decide +kernel)
  have p4_29 := phi13_pow_step ι ζ hζ 1056 782 1056 1629 28 1 p4_28 p4_1 (by decide +kernel)
  have p4_58 := phi13_pow_step ι ζ hζ 1056 1629 1629 3598 29 29 p4_29 p4_29 (by decide +kernel)
  have p4_59 := phi13_pow_step ι ζ hζ 1056 3598 1056 2032 58 1 p4_58 p4_1 (by decide +kernel)
  have p5_1 : (V 1057)^1=V 1057 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 1057 1057 1057 1153 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_3 := phi13_pow_step ι ζ hζ 1057 1153 1057 4042 2 1 p5_2 p5_1 (by decide +kernel)
  have p5_6 := phi13_pow_step ι ζ hζ 1057 4042 4042 3345 3 3 p5_3 p5_3 (by decide +kernel)
  have p5_7 := phi13_pow_step ι ζ hζ 1057 3345 1057 2718 6 1 p5_6 p5_1 (by decide +kernel)
  have p5_14 := phi13_pow_step ι ζ hζ 1057 2718 2718 886 7 7 p5_7 p5_7 (by decide +kernel)
  have p5_28 := phi13_pow_step ι ζ hζ 1057 886 886 2755 14 14 p5_14 p5_14 (by decide +kernel)
  have p5_29 := phi13_pow_step ι ζ hζ 1057 2755 1057 14 28 1 p5_28 p5_1 (by decide +kernel)
  have p5_58 := phi13_pow_step ι ζ hζ 1057 14 14 84 29 29 p5_29 p5_29 (by decide +kernel)
  have p5_59 := phi13_pow_step ι ζ hζ 1057 84 1057 1313 58 1 p5_58 p5_1 (by decide +kernel)
  have a0 : V 6+1=V 7 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 6 1 7 (by decide +kernel)
  have d0 : (V 6+1)^59+(V 6)^59=V 721 := by
    rw [a0]
    change (phi13WordVal ι ζ 7)^59+(phi13WordVal ι ζ 6)^59=phi13WordVal ι ζ 721
    rw [p1_59,p0_59]
    exact phi13_add_words ι ζ 4088 3369 721 (by decide +kernel)
  have d1 : (V 7+1)^59+(V 7)^59=V 721 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 264+1=V 265 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 264 1 265 (by decide +kernel)
  have d2 : (V 264+1)^59+(V 264)^59=V 721 := by
    rw [a2]
    change (phi13WordVal ι ζ 265)^59+(phi13WordVal ι ζ 264)^59=phi13WordVal ι ζ 721
    rw [p3_59,p2_59]
    exact phi13_add_words ι ζ 297 1016 721 (by decide +kernel)
  have d3 : (V 265+1)^59+(V 265)^59=V 721 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 1056+1=V 1057 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 1056 1 1057 (by decide +kernel)
  have d4 : (V 1056+1)^59+(V 1056)^59=V 721 := by
    rw [a4]
    change (phi13WordVal ι ζ 1057)^59+(phi13WordVal ι ζ 1056)^59=phi13WordVal ι ζ 721
    rw [p5_59,p4_59]
    exact phi13_add_words ι ζ 1313 2032 721 (by decide +kernel)
  have d5 : (V 1057+1)^59+(V 1057)^59=V 721 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 6,V 7,V 264,V 265,V 1056,V 1057]
  have hmem (i : Fin 6) : (f i+1)^59+(f i)^59=V 721 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 7 6 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 264 6 270 2673 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 264 7 271 1273 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 265 6 271 1273 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 265 7 270 2673 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 265 264 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 1056 6 1062 3878 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 1056 7 1063 1386 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 1056 264 1320 1513 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 1056 265 1321 2040 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 1057 6 1063 1386 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 1057 7 1062 3878 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 1057 264 1321 2040 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 1057 265 1320 1513 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 1057 1056 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 721,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_89 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^89+x^89=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 3834)^1=V 3834 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 3834 3834 3834 2073 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_4 := phi13_pow_step ι ζ hζ 3834 2073 2073 833 2 2 p0_2 p0_2 (by decide +kernel)
  have p0_5 := phi13_pow_step ι ζ hζ 3834 833 3834 256 4 1 p0_4 p0_1 (by decide +kernel)
  have p0_10 := phi13_pow_step ι ζ hζ 3834 256 256 8 5 5 p0_5 p0_5 (by decide +kernel)
  have p0_11 := phi13_pow_step ι ζ hζ 3834 8 3834 2092 10 1 p0_10 p0_1 (by decide +kernel)
  have p0_22 := phi13_pow_step ι ζ hζ 3834 2092 2092 1616 11 11 p0_11 p0_11 (by decide +kernel)
  have p0_44 := phi13_pow_step ι ζ hζ 3834 1616 1616 3679 22 22 p0_22 p0_22 (by decide +kernel)
  have p0_88 := phi13_pow_step ι ζ hζ 3834 3679 3679 3082 44 44 p0_44 p0_44 (by decide +kernel)
  have p0_89 := phi13_pow_step ι ζ hζ 3834 3082 3834 4025 88 1 p0_88 p0_1 (by decide +kernel)
  have p1_1 : (V 3835)^1=V 3835 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 3835 3835 3835 2072 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_4 := phi13_pow_step ι ζ hζ 3835 2072 2072 832 2 2 p1_2 p1_2 (by decide +kernel)
  have p1_5 := phi13_pow_step ι ζ hζ 3835 832 3835 3258 4 1 p1_4 p1_1 (by decide +kernel)
  have p1_10 := phi13_pow_step ι ζ hζ 3835 3258 3258 1990 5 5 p1_5 p1_5 (by decide +kernel)
  have p1_11 := phi13_pow_step ι ζ hζ 3835 1990 3835 1338 10 1 p1_10 p1_1 (by decide +kernel)
  have p1_22 := phi13_pow_step ι ζ hζ 3835 1338 1338 1484 11 11 p1_11 p1_11 (by decide +kernel)
  have p1_44 := phi13_pow_step ι ζ hζ 3835 1484 1484 3877 22 22 p1_22 p1_22 (by decide +kernel)
  have p1_88 := phi13_pow_step ι ζ hζ 3835 3877 3877 1721 44 44 p1_44 p1_44 (by decide +kernel)
  have p1_89 := phi13_pow_step ι ζ hζ 3835 1721 3835 3954 88 1 p1_88 p1_1 (by decide +kernel)
  have p2_1 : (V 4084)^1=V 4084 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 4084 4084 4084 2117 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_4 := phi13_pow_step ι ζ hζ 4084 2117 2117 3566 2 2 p2_2 p2_2 (by decide +kernel)
  have p2_5 := phi13_pow_step ι ζ hζ 4084 3566 4084 73 4 1 p2_4 p2_1 (by decide +kernel)
  have p2_10 := phi13_pow_step ι ζ hζ 4084 73 73 4030 5 5 p2_5 p2_5 (by decide +kernel)
  have p2_11 := phi13_pow_step ι ζ hζ 4084 4030 4084 2798 10 1 p2_10 p2_1 (by decide +kernel)
  have p2_22 := phi13_pow_step ι ζ hζ 4084 2798 2798 2441 11 11 p2_11 p2_11 (by decide +kernel)
  have p2_44 := phi13_pow_step ι ζ hζ 4084 2441 2441 587 22 22 p2_22 p2_22 (by decide +kernel)
  have p2_88 := phi13_pow_step ι ζ hζ 4084 587 587 3994 44 44 p2_44 p2_44 (by decide +kernel)
  have p2_89 := phi13_pow_step ι ζ hζ 4084 3994 4084 2992 88 1 p2_88 p2_1 (by decide +kernel)
  have p3_1 : (V 4085)^1=V 4085 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 4085 4085 4085 2116 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_4 := phi13_pow_step ι ζ hζ 4085 2116 2116 3567 2 2 p3_2 p3_2 (by decide +kernel)
  have p3_5 := phi13_pow_step ι ζ hζ 4085 3567 4085 594 4 1 p3_4 p3_1 (by decide +kernel)
  have p3_10 := phi13_pow_step ι ζ hζ 4085 594 594 3803 5 5 p3_5 p3_5 (by decide +kernel)
  have p3_11 := phi13_pow_step ι ζ hζ 4085 3803 4085 1023 10 1 p3_10 p3_1 (by decide +kernel)
  have p3_22 := phi13_pow_step ι ζ hζ 4085 1023 1023 2688 11 11 p3_11 p3_11 (by decide +kernel)
  have p3_44 := phi13_pow_step ι ζ hζ 4085 2688 2688 546 22 22 p3_22 p3_22 (by decide +kernel)
  have p3_88 := phi13_pow_step ι ζ hζ 4085 546 546 1060 44 44 p3_44 p3_44 (by decide +kernel)
  have p3_89 := phi13_pow_step ι ζ hζ 4085 1060 4085 2939 88 1 p3_88 p3_1 (by decide +kernel)
  have p4_1 : (V 3866)^1=V 3866 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 3866 3866 3866 1004 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_4 := phi13_pow_step ι ζ hζ 3866 1004 1004 2949 2 2 p4_2 p4_2 (by decide +kernel)
  have p4_5 := phi13_pow_step ι ζ hζ 3866 2949 3866 768 4 1 p4_4 p4_1 (by decide +kernel)
  have p4_10 := phi13_pow_step ι ζ hζ 3866 768 768 40 5 5 p4_5 p4_5 (by decide +kernel)
  have p4_11 := phi13_pow_step ι ζ hζ 3866 40 3866 1123 10 1 p4_10 p4_1 (by decide +kernel)
  have p4_22 := phi13_pow_step ι ζ hζ 3866 1123 1123 2938 11 11 p4_11 p4_11 (by decide +kernel)
  have p4_44 := phi13_pow_step ι ζ hζ 3866 2938 2938 2195 22 22 p4_22 p4_22 (by decide +kernel)
  have p4_88 := phi13_pow_step ι ζ hζ 3866 2195 2195 775 44 44 p4_44 p4_44 (by decide +kernel)
  have p4_89 := phi13_pow_step ι ζ hζ 3866 775 3866 974 88 1 p4_88 p4_1 (by decide +kernel)
  have p5_1 : (V 3867)^1=V 3867 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 3867 3867 3867 1005 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_4 := phi13_pow_step ι ζ hζ 3867 1005 1005 2948 2 2 p5_2 p5_2 (by decide +kernel)
  have p5_5 := phi13_pow_step ι ζ hζ 3867 2948 3867 1950 4 1 p5_4 p5_1 (by decide +kernel)
  have p5_10 := phi13_pow_step ι ζ hζ 3867 1950 1950 510 5 5 p5_5 p5_5 (by decide +kernel)
  have p5_11 := phi13_pow_step ι ζ hζ 3867 510 3867 1981 10 1 p5_10 p5_1 (by decide +kernel)
  have p5_22 := phi13_pow_step ι ζ hζ 3867 1981 1981 1531 11 11 p5_11 p5_11 (by decide +kernel)
  have p5_44 := phi13_pow_step ι ζ hζ 3867 1531 1531 2608 22 22 p5_22 p5_22 (by decide +kernel)
  have p5_88 := phi13_pow_step ι ζ hζ 3867 2608 2608 1824 44 44 p5_44 p5_44 (by decide +kernel)
  have p5_89 := phi13_pow_step ι ζ hζ 3867 1824 3867 773 88 1 p5_88 p5_1 (by decide +kernel)
  have a0 : V 3834+1=V 3835 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 3834 1 3835 (by decide +kernel)
  have d0 : (V 3834+1)^89+(V 3834)^89=V 203 := by
    rw [a0]
    change (phi13WordVal ι ζ 3835)^89+(phi13WordVal ι ζ 3834)^89=phi13WordVal ι ζ 203
    rw [p1_89,p0_89]
    exact phi13_add_words ι ζ 3954 4025 203 (by decide +kernel)
  have d1 : (V 3835+1)^89+(V 3835)^89=V 203 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 4084+1=V 4085 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 4084 1 4085 (by decide +kernel)
  have d2 : (V 4084+1)^89+(V 4084)^89=V 203 := by
    rw [a2]
    change (phi13WordVal ι ζ 4085)^89+(phi13WordVal ι ζ 4084)^89=phi13WordVal ι ζ 203
    rw [p3_89,p2_89]
    exact phi13_add_words ι ζ 2939 2992 203 (by decide +kernel)
  have d3 : (V 4085+1)^89+(V 4085)^89=V 203 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 3866+1=V 3867 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 3866 1 3867 (by decide +kernel)
  have d4 : (V 3866+1)^89+(V 3866)^89=V 203 := by
    rw [a4]
    change (phi13WordVal ι ζ 3867)^89+(phi13WordVal ι ζ 3866)^89=phi13WordVal ι ζ 203
    rw [p5_89,p4_89]
    exact phi13_add_words ι ζ 773 974 203 (by decide +kernel)
  have d5 : (V 3867+1)^89+(V 3867)^89=V 203 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 3834,V 3835,V 4084,V 4085,V 3866,V 3867]
  have hmem (i : Fin 6) : (f i+1)^89+(f i)^89=V 203 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 3835 3834 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 4084 3834 270 2673 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 4084 3835 271 1273 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 4085 3834 271 1273 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 4085 3835 270 2673 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 4085 4084 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 3866 3834 480 529 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 3866 3835 481 1752 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 3866 4084 238 2700 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 3866 4085 239 2605 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 3867 3834 481 1752 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 3867 3835 480 529 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 3867 4084 239 2605 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 3867 4085 238 2700 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 3867 3866 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 203,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_97 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^97+x^97=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 258)^1=V 258 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 258 258 258 12 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_3 := phi13_pow_step ι ζ hζ 258 12 258 3096 2 1 p0_2 p0_1 (by decide +kernel)
  have p0_6 := phi13_pow_step ι ζ hζ 258 3096 3096 960 3 3 p0_3 p0_3 (by decide +kernel)
  have p0_12 := phi13_pow_step ι ζ hζ 258 960 960 4053 6 6 p0_6 p0_6 (by decide +kernel)
  have p0_24 := phi13_pow_step ι ζ hζ 258 4053 4053 3140 12 12 p0_12 p0_12 (by decide +kernel)
  have p0_48 := phi13_pow_step ι ζ hζ 258 3140 3140 3439 24 24 p0_24 p0_24 (by decide +kernel)
  have p0_96 := phi13_pow_step ι ζ hζ 258 3439 3439 2338 48 48 p0_48 p0_48 (by decide +kernel)
  have p0_97 := phi13_pow_step ι ζ hζ 258 2338 258 4082 96 1 p0_96 p0_1 (by decide +kernel)
  have p1_1 : (V 259)^1=V 259 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 259 259 259 13 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_3 := phi13_pow_step ι ζ hζ 259 13 259 3351 2 1 p1_2 p1_1 (by decide +kernel)
  have p1_6 := phi13_pow_step ι ζ hζ 259 3351 3351 925 3 3 p1_3 p1_3 (by decide +kernel)
  have p1_12 := phi13_pow_step ι ζ hζ 259 925 925 379 6 6 p1_6 p1_6 (by decide +kernel)
  have p1_24 := phi13_pow_step ι ζ hζ 259 379 379 2738 12 12 p1_12 p1_12 (by decide +kernel)
  have p1_48 := phi13_pow_step ι ζ hζ 259 2738 2738 1830 24 24 p1_24 p1_24 (by decide +kernel)
  have p1_96 := phi13_pow_step ι ζ hζ 259 1830 1830 1212 48 48 p1_48 p1_48 (by decide +kernel)
  have p1_97 := phi13_pow_step ι ζ hζ 259 1212 259 3614 96 1 p1_96 p1_1 (by decide +kernel)
  have p2_1 : (V 3074)^1=V 3074 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 3074 3074 3074 644 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_3 := phi13_pow_step ι ζ hζ 3074 644 3074 2566 2 1 p2_2 p2_1 (by decide +kernel)
  have p2_6 := phi13_pow_step ι ζ hζ 3074 2566 2566 564 3 3 p2_3 p2_3 (by decide +kernel)
  have p2_12 := phi13_pow_step ι ζ hζ 3074 564 564 1328 6 6 p2_6 p2_6 (by decide +kernel)
  have p2_24 := phi13_pow_step ι ζ hζ 3074 1328 1328 1416 12 12 p2_12 p2_12 (by decide +kernel)
  have p2_48 := phi13_pow_step ι ζ hζ 3074 1416 1416 202 24 24 p2_24 p2_24 (by decide +kernel)
  have p2_96 := phi13_pow_step ι ζ hζ 3074 202 202 4025 48 48 p2_48 p2_48 (by decide +kernel)
  have p2_97 := phi13_pow_step ι ζ hζ 3074 4025 3074 3732 96 1 p2_96 p2_1 (by decide +kernel)
  have p3_1 : (V 3075)^1=V 3075 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 3075 3075 3075 645 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_3 := phi13_pow_step ι ζ hζ 3075 645 3075 1153 2 1 p3_2 p3_1 (by decide +kernel)
  have p3_6 := phi13_pow_step ι ζ hζ 3075 1153 1153 131 3 3 p3_3 p3_3 (by decide +kernel)
  have p3_12 := phi13_pow_step ι ζ hζ 3075 131 131 7 6 6 p3_6 p3_6 (by decide +kernel)
  have p3_24 := phi13_pow_step ι ζ hζ 3075 7 7 21 12 12 p3_12 p3_12 (by decide +kernel)
  have p3_48 := phi13_pow_step ι ζ hζ 3075 21 21 273 24 24 p3_24 p3_24 (by decide +kernel)
  have p3_96 := phi13_pow_step ι ζ hζ 3075 273 273 265 48 48 p3_48 p3_48 (by decide +kernel)
  have p3_97 := phi13_pow_step ι ζ hζ 3075 265 3075 3960 96 1 p3_96 p3_1 (by decide +kernel)
  have p4_1 : (V 978)^1=V 978 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 978 978 978 3793 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_3 := phi13_pow_step ι ζ hζ 978 3793 978 55 2 1 p4_2 p4_1 (by decide +kernel)
  have p4_6 := phi13_pow_step ι ζ hζ 978 55 55 1301 3 3 p4_3 p4_3 (by decide +kernel)
  have p4_12 := phi13_pow_step ι ζ hζ 978 1301 1301 409 6 6 p4_6 p4_6 (by decide +kernel)
  have p4_24 := phi13_pow_step ι ζ hζ 978 409 409 331 12 12 p4_12 p4_12 (by decide +kernel)
  have p4_48 := phi13_pow_step ι ζ hζ 978 331 331 4018 24 24 p4_24 p4_24 (by decide +kernel)
  have p4_96 := phi13_pow_step ι ζ hζ 978 4018 4018 1966 48 48 p4_48 p4_48 (by decide +kernel)
  have p4_97 := phi13_pow_step ι ζ hζ 978 1966 978 1174 96 1 p4_96 p4_1 (by decide +kernel)
  have p5_1 : (V 979)^1=V 979 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 979 979 979 3792 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_3 := phi13_pow_step ι ζ hζ 979 3792 979 3381 2 1 p5_2 p5_1 (by decide +kernel)
  have p5_6 := phi13_pow_step ι ζ hζ 979 3381 3381 1945 3 3 p5_3 p5_3 (by decide +kernel)
  have p5_12 := phi13_pow_step ι ζ hζ 979 1945 1945 491 6 6 p5_6 p5_6 (by decide +kernel)
  have p5_24 := phi13_pow_step ι ζ hζ 979 491 491 2992 12 12 p5_12 p5_12 (by decide +kernel)
  have p5_48 := phi13_pow_step ι ζ hζ 979 2992 2992 1834 24 24 p5_24 p5_24 (by decide +kernel)
  have p5_96 := phi13_pow_step ι ζ hζ 979 1834 1834 1260 48 48 p5_48 p5_48 (by decide +kernel)
  have p5_97 := phi13_pow_step ι ζ hζ 979 1260 979 1402 96 1 p5_96 p5_1 (by decide +kernel)
  have a0 : V 258+1=V 259 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 258 1 259 (by decide +kernel)
  have d0 : (V 258+1)^97+(V 258)^97=V 492 := by
    rw [a0]
    change (phi13WordVal ι ζ 259)^97+(phi13WordVal ι ζ 258)^97=phi13WordVal ι ζ 492
    rw [p1_97,p0_97]
    exact phi13_add_words ι ζ 3614 4082 492 (by decide +kernel)
  have d1 : (V 259+1)^97+(V 259)^97=V 492 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 3074+1=V 3075 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 3074 1 3075 (by decide +kernel)
  have d2 : (V 3074+1)^97+(V 3074)^97=V 492 := by
    rw [a2]
    change (phi13WordVal ι ζ 3075)^97+(phi13WordVal ι ζ 3074)^97=phi13WordVal ι ζ 492
    rw [p3_97,p2_97]
    exact phi13_add_words ι ζ 3960 3732 492 (by decide +kernel)
  have d3 : (V 3075+1)^97+(V 3075)^97=V 492 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 978+1=V 979 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 978 1 979 (by decide +kernel)
  have d4 : (V 978+1)^97+(V 978)^97=V 492 := by
    rw [a4]
    change (phi13WordVal ι ζ 979)^97+(phi13WordVal ι ζ 978)^97=phi13WordVal ι ζ 492
    rw [p5_97,p4_97]
    exact phi13_add_words ι ζ 1402 1174 492 (by decide +kernel)
  have d5 : (V 979+1)^97+(V 979)^97=V 492 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 258,V 259,V 3074,V 3075,V 978,V 979]
  have hmem (i : Fin 6) : (f i+1)^97+(f i)^97=V 492 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 259 258 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 3074 258 3328 3738 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 3074 259 3329 1343 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 3075 258 3329 1343 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 3075 259 3328 3738 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 3075 3074 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 978 258 720 3085 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 978 259 721 3805 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 978 3074 4048 4041 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 978 3075 4049 2951 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 979 258 721 3805 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 979 259 720 3085 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 979 3074 4049 2951 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 979 3075 4048 4041 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 979 978 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 492,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

end

section

open OMA.S_oeis_a401119

def twelveClassReps : List ℕ := [41, 59, 89, 97, 101, 157, 187, 209, 251, 283, 307, 341, 367, 397, 461, 479, 671]

theorem twelve_residual_exclusions : ∀ r ∈ twelveClassReps, 4 < diffUnif 12 r := by
  let K := GaloisField 2 12
  let ι := algebraMap (ZMod 2) K
  obtain ⟨ζ,hζ⟩ := exists_phi13_root
  have hdesc {d : ℕ} (h : ∃ x : K, x^16 ≠ x ∧ ((x+1)^d+x^d)^16=(x+1)^d+x^d) :
      4 < diffUnif 12 d := by
    obtain ⟨x,hx,ho⟩ := h
    exact diffUnif_gt_four_of_odd_descent_witness (e:=4) (m:=3) (by decide) (by decide)
      (by decide) _ x ho rfl hx
  have hsix {d : ℕ} (h : ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^d+x^d=b})) :
      4 < diffUnif 12 d := by
    obtain ⟨b,⟨f⟩⟩ := h
    have hm : ∀ i ∈ (Set.univ : Set (Fin 6)), (f i).val ∈ differenceFiber d (1:K) b :=
      fun i _ => (f i).property
    have hi : Function.Injective (fun i => (f i).val) := Subtype.val_injective.comp f.injective
    have hc := Set.ncard_le_ncard_of_injOn _ hm hi.injOn
    have hlo : 6 ≤ (differenceFiber d (1:K) b).ncard := by simpa using hc
    have hdu := ncard_differenceFiber_le_diffUnif 12 d 1 b one_ne_zero
    omega
  intro r hr
  simp only [twelveClassReps,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hdesc (odd_twelfth_certificate_41 ι hζ)
  · exact hsix (phi13_six_59 ι ζ hζ)
  · exact hsix (phi13_six_89 ι ζ hζ)
  · exact hsix (phi13_six_97 ι ζ hζ)
  · exact hdesc (odd_twelfth_certificate_101 ι hζ)
  · exact hdesc (odd_twelfth_certificate_157 ι hζ)
  · exact hdesc (odd_twelfth_certificate_187 ι hζ)
  · exact hsix (phi13_six_209 ι ζ hζ)
  · exact hdesc (odd_twelfth_certificate_251 ι hζ)
  · exact hdesc (odd_twelfth_certificate_283 ι hζ)
  · exact hsix (phi13_six_307 ι ζ hζ)
  · exact hsix (phi13_six_341 ι ζ hζ)
  · exact hdesc (odd_twelfth_certificate_367 ι hζ)
  · exact hdesc (odd_twelfth_certificate_397 ι hζ)
  · exact hsix (phi13_six_461 ι ζ hζ)
  · exact hsix (phi13_six_479 ι ζ hζ)
  · exact hdesc (odd_twelfth_certificate_671 ι hζ)

def twelveCodeWords : List ℕ := [
  1809258296079412344106219713829877779620847892857050250063801125845680128256,
  8861847575716419609587286877400039595850412575730613738143098123355291651,
  10601109348716622118380405212039391840151819381785624680681103348427915265,
  452313010345006485854787787646537477413013268247650197959845169917933406720,
  5976912336320659698987711222372850353155816144462689264598092863896551426,
  904625897470511542896622387190033008561262569693496250533987787660851150848,
  43874346312577251048352061185801326574616413851246497811057816650124844794624,
  3540609987750686749329203754206245190957372336500670718810545738202873856,
  96255436191999984490119761443797770351969727820950757719176644658435,
  1356952376243323134602054245088959690801417551925766152014982910742750036480,
  41410795663129222882714609020206229390087625244912062935174482774458368,
  3171490481382512188389615578181775237577083468824462548391473712887379265282,
  1267117502997732855960557360822772998206666041781912863291869526818816,
  151948847781565635828399404027964503195324379603058548875028445402578485248,
  98607734685281634587544358268955801334286605667627060666313702158989524992256,
  483203124938093380270351646935609713157241889805544076218616708923195392,
  8848038870475795859066061056056940205685270530585622911103760009051635713,
  315940095172941616282698821583316714881557960861217069455198126086,
  99961139590821771592631655814749555206682311880435120563586309747503215612928,
  1766847066012525326319447988257490920276234449869324239746682727459454983,
  104031955363081520616919049031625366445509957688868799291336848456695303635712,
  84130196738236779481791621905976916417094700151257537576366746705226039951616,
  324727167828054157098769141016603748095521872213056690478183656233927704579,
  7067415219420158591078934578735555114137182639142813297888989050828751361,
  452347465235005356964229312490557056231840765632004552879375419628301846016,
  41410583393336425725628044339549984493274647467810786577023634153603072,
  906392544863192958332065727372682312729345916337373386584444880737559117824,
  23050754400413919911426486803528431010994038216686038228789333622980608,
  3533694214711629549578870836796272710166494076050115016946265549109854208,
  386939588066307776568705795665460258806149365603370911922021635899841865475,
  1356952349327236231121420523807108882674481238874221582497064151694629143040,
  27607330531749430377065147573754068694523380213108451766118786185297925,
  5300595219695572294277534016244865592943217172382271501825594218862608386,
  904625858927453335820655221793399499200782729576165304740341277314286419968,
  20705239451779314348346245397762158703130981651827813328118767241134087,
  30757273726304257118125933815189614502981739838710713127226435823887437529344,
  386497796244630789375901486391422621853110187384680897433803738536291584,
  392253851873494926030357851607650867884199180513196403493095194969501859841,
  452316731131526546947950612387190690175830209288888336568106979503646967044,
  2713911654151600033998033856411729980198015420216723788531124191926048261632,
  527795599339566835155188288735752010735965208175171198733053394944,
  3574331612046671523855769855453782671208329303108896200180585827591729971243,
  6901746351611427056102417325572405016455649742784826500010534408159232,
  330400401851566663737758242747841091441363888833525665370595601096602812419,
  1501820032021584614694058063563520246722361696773198525408484641763009495553,
  452317809296962500377204766963272466597383273124479370688683939111299449856,
  5328148285035316224953666668862678210736664608266387059135130471198031874,
  135221286226271996140084331144322007434037791919503483747867801157638,
  64680737509167184919346682832354958943291020825160670791716903775229211771648,
  3540595878371847493484659516013747335658861486280079245890341067963760640,
  82775461251486428771864788132678897341060417771630533839466956604416,
  1356952349245507362018768777781811209209638316144898348325755874118820102656,
  1021458775261884723313643732601447532057542171947886736919654646232907776,
  2266864838136242316576058252336588254106013200561624842083961184396387550466,
  904625805007592140304780558248156517862136597018211960145918889046243803136,
  20705450076886568710917625954322423248208563662087906602353213521199104,
  3169723634844300083206414336796998509833865406577326919838134625154776432896,
  48393104269142459075633555386397237294290680609672680445657519978119168,
  210254800771979660824398781280033402624919735964423600932081979305283289089,
  452318779771536381667271485195842627916085731327207506055084272509939381047,
  1810031345590146221583395497287891676421992144368391451996848415191578379264,
  1766860335361262985782647511803832244746091067987215999765697675430789125,
  10601217399029085031038222630254991999363869878577346048190822567701905414,
  11760134063166982978452215416004690412638620495817657314816863813044000653568,
  12788935981425667074858114296153699791807665810572271181284937218280914947,
  1356938572709745851102109417738004986625456033156742576259405017415233307136,
  453147959894110893443579080054505698643274137845276965459072769566783328256,
  6301294414619828751199867232200425923459668204202354677577133522797395970,
  906395497714792936663746776407250731789301967250136509484435716435165052932,
  2713897796739050082802983800041825475767937455900831960976313063052352160512,
  6902274554688801093004210833790094663206814866182687904791879712112640,
  121912448101583875711324718975410037223531079498539869369730989530848167683,
  13830452649889906671780668154411994574393355409410962476444021706063872,
  339385314947500621301107691233724817854510318483597281919298961427,
  83683177583018521584921309678241736150655306853941045903685181391142700211202,
  6012069340903035185043946962000876661592800894419459343693703721058304,
  8854940773969263429105485867217093198131412656482883737637856191317409797,
  3533694550811666327375530804066350132652403952349387025052987024170024960,
  80879841611273354090820588964585190811814465241917718693382950692608,
  12381732948610547200025056005254146968102668862888647062420522864297902081,
  452313037302893064705384860291077344106413199000222716430600674097806442496,
  30306437828797406693343320140695651219237370617518053822215982138768226483968,
  1766868021924438951186858582767678907823516629951258731594501747585843244,
  2268637886093696841470556848760117126621605052777472055556318544228020912900,
  2713877091570359847067929465765409556684709469012757126443750438244783751424,
  41411005464954004172267479121056041000831603235196817062169245014491136,
  1356938545749807218641690918665320367695757291976313468732129854570725638657,
  53380694404172143265087568133838903161511590135987132684062808598380544,
  5300541299647444730867614912062814666334446319016841844265947833905119234,
  906394781906884547133540290900462064820854711042585203421592743920239902787,
  1809278596919664084800106604780402448530732039702038066066069031710607344384,
  3540608724004304050752151585623339265183589158358898145862757180600614912,
  10601163689761081064104922084054331698943499219765465948441767873884454915,
  1356938572711809143907223105695029748123408593339571008156847950425970114560,
  862718295817083586512893317247359284173786663268669629961291759259484167,
  15830949700519635922397992858824148558811761730745175073821901542608619985408,
  904625697167836003500542368818474144892712315917198667690735695863717363712,
  254425977538711973066214586248736356317272312647977567076050173646638153807,
  2265097957265853531702995799894880499412974187278799570649482950332590850304,
  34589612398319078105163112401672930453213936130316814686106721961641472,
  13803494339091054760824892529606185509998336658164591190275014667862016,
  315940095160770324594114585511800467664681372177947430641071032155,
  48366144320868321734543933365181544177741828711006586036822987312922624,
  1766847803198554451996314141637631367966015734717071289530793895911292966,
  30228992200721965533052105791933559778240121754352233534004884415001185485568,
  1809258296140707388866434638900150381671113215084758684089395917311170445568,
  8861842310101836181728213590291737643935578199985361555593222505776939011,
  10601109348811431462991685642578110681717827618509963141703341024479281153,
  452312848585326482947596685648802823417570342302892364206513697856558217472,
  6218473458458329431547927677775553705281507160398406919982465641980362754,
  904625899471445084599208934453396931831725928463105783497129712700203466752,
  15378657557070508952524001398087132323941239746906480216271226543919215608576,
  6911645702251396914998143707395830808488822487299018161149006965768192,
  7067493044845354471449802654093360238386542614718846979634060437005272323,
  13830549850362814764966927146469426459002009854262212246308616832811520,
  41410795663129222862136666011188606698840592942528762295032091066236928,
  3171490481382520223088074036665307099845701614401572914138647642281609266946,
  3235193609699729561069187198848689000485609704742574948425143024680960,
  233223812761782691128561387649679362182092113932765190292535335742086578232,
  14929857697377353793032480178733548749109589828457755630039854067843250257920,
  1559875555037421336378126983177318634359494667078063744139199734203352064,
  8848038863482401490451309521317477888305134595141215418183757540014161921,
  135115673430912060786836068902803278137730046103173906675106238693382,
  14474011208584424190085553722159808728677703292770363086108693341726652467968,
  1766847066012525301850229059590535656131813995763097696472139173826920455,
  14021698495011509330627541153778125607861725270847359581273704451493326750464,
  13569392359247222895553052916307727969970031014767207887916798479448408195328,
  47884318997464807294824388093192782616727632971327752522239210497484521475]

def twelveReductionCode (d : ℕ) : ℕ :=
  ((twelveCodeWords.getD (d / 32) 0) / 256^(d%32)) % 256

def twelveReducedIntegerTest (d : ℕ) : Prop :=
  let c := twelveReductionCode d
  if c = 0 then d.gcd 4095 ≠ 1
  else if c < 4 then d%7 = 2^(c-1)
  else if c < 8 then d%15 = 2^(c-4)
  else if c < 14 then d%63 = 2^(c-8)
  else if c < 38 then orbit 12 d ∈ twelvePositiveOrbits
  else
    let k := (c-38)/12
    let j := (c-38)%12
    let r := twelveClassReps.getD k 0
    k < twelveClassReps.length ∧
      (d = (2^j*r)%4095 ∨ (d*r)%4095 = 2^j)

end

end MathFleet.W23.A401119
